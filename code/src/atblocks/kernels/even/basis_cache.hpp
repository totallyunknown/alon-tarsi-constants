// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Same-field canonical bases shared by semantically identical nodes in
// independent plans. No local node IDs are persisted. Optional, scalar only.
#include <array>
#include <filesystem>
#include <fcntl.h>
#include <unistd.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <cerrno>
#include <CommonCrypto/CommonDigest.h>
#ifndef AT_BASIS_CACHE_BUILD
#error "basis cache requires a frozen source binding"
#endif
using BCDigest = std::array<unsigned char, 32>;
struct BCHash {
    CC_SHA256_CTX ctx;
    BCHash() { CC_SHA256_Init(&ctx); }
    void bytes(const void *p, size_t n) {
        const auto *b = static_cast<const unsigned char *>(p);
        while (n) {
            size_t k = std::min<size_t>(n, 1U << 30);
            CC_SHA256_Update(&ctx, b, CC_LONG(k));
            b += k;
            n -= k;
        }
    }
    void word(W x) { bytes(&x, sizeof(x)); }
    BCDigest finish() {
        BCDigest a;
        CC_SHA256_Final(a.data(), &ctx);
        return a;
    }
};
static std::string bc_hex(const BCDigest &a) {
    static const char *h = "0123456789abcdef";
    std::string s;
    for (auto x : a) {
        s += h[x >> 4];
        s += h[x & 15];
    }
    return s;
}
static int bc_mode = 0, bc_minrank = 64, bc_lock = -1;
static W bc_limit = 0, bc_used = 0;
static std::string bc_directory;
static std::mutex bc_mutex;
static std::vector<BCDigest> bc_fingerprints;
static std::vector<uint8_t> bc_ready;
static std::atomic<W> bc_hits{0}, bc_misses{0}, bc_writes{0}, bc_loaded_values{0}, bc_compared_values{0},
    bc_bytes_read{0}, bc_bytes_written{0}, bc_read_ns{0}, bc_write_ns{0}, bc_saved_basis_ns{0};
static void bc_config() {
    const char *m = std::getenv("AT_BASIS_CACHE_MODE");
    if (!m)
        return;
    bc_mode = std::stoi(m);
    const char *dir = std::getenv("AT_BASIS_CACHE_DIRECTORY");
    const char *cap = std::getenv("AT_BASIS_CACHE_BYTES");
    if (bc_mode < 1 || bc_mode > 3 || !dir || !cap || P > 65535)
        throw std::runtime_error("basis cache configuration");
    bc_directory = dir;
    bc_limit = std::stoull(cap);
    if (!bc_limit || !std::filesystem::is_directory(dir))
        throw std::runtime_error("basis cache directory/budget");
    if (const char *q = std::getenv("AT_BASIS_CACHE_MINRANK"))
        bc_minrank = std::stoi(q);
    if (bc_minrank < 1)
        throw std::runtime_error("basis cache minimum rank");
    if (bc_mode == 1) {
        bc_lock = open((bc_directory + "/.writer-lock").c_str(), O_CREAT | O_RDWR | O_NOFOLLOW, 0600);
        if (bc_lock < 0 || flock(bc_lock, LOCK_EX | LOCK_NB))
            throw std::runtime_error("basis cache writer already active");
    }
    for (const auto &f : std::filesystem::directory_iterator(dir))
        if (f.is_regular_file() && f.path().extension() == ".bin") {
            W n = f.file_size();
            if (n > bc_limit - bc_used)
                throw std::runtime_error("basis cache existing disk budget");
            bc_used += n;
        }
    bc_fingerprints.resize(nodes.size());
    bc_ready.assign(nodes.size(), 0);
}
static BCDigest bc_key(int id) {
    const auto &n = nodes[id];
    BCHash h;
    std::string binding = AT_BASIS_CACHE_BUILD;
    h.bytes(binding.data(), binding.size());
    h.word(1);
    h.word(P);
    h.word(n.nu);
    h.word(n.d);
    h.word(n.q);
    h.word(basis_block_size);
    h.word(basis_panel_enabled);
    h.word(projector_swap_mode);
    h.word(n.content.size());
    for (int x : n.content)
        h.word(x);
    h.word(n.child_ids.size());
    for (int c : n.child_ids) {
        if (!bc_ready.at(c))
            throw std::runtime_error("basis cache missing child fingerprint");
        h.bytes(bc_fingerprints[c].data(), 32);
    }
    return h.finish();
}
static BCDigest bc_value_digest(int id, const BCDigest &key) {
    const auto &n = nodes[id];
    BCHash h;
    h.bytes(key.data(), 32);
    h.word(n.D);
    h.word(n.g);
    auto vec = [&](const auto &v) {
        h.word(v.size());
        h.bytes(v.data(), v.size() * sizeof(v[0]));
    };
    vec(n.X);
    vec(n.norms);
    vec(n.inorms);
    vec(n.ambient_norms);
    vec(n.pivots);
    return h.finish();
}
struct BCFile {
    int fd = -1;
    std::string temporary;
    ~BCFile() {
        if (fd >= 0)
            close(fd);
        if (!temporary.empty())
            unlink(temporary.c_str());
    }
    void transfer(void *p, W bytes, bool writing) {
        auto *b = static_cast<unsigned char *>(p);
        while (bytes) {
            check();
            size_t take = size_t(std::min<W>(bytes, 1U << 30));
            ssize_t got = writing ? write(fd, b, take) : read(fd, b, take);
            if (got < 0 && errno == EINTR)
                continue;
            if (got <= 0)
                throw std::runtime_error("basis cache I/O or truncation");
            b += got;
            bytes -= got;
        }
    }
};
static W bc_file_bytes(int D, int q) {
    return 72 + 2 * (W(D) * q + 2 * W(q) + D) + 4 * W(q);
}
static void bc_transfer_values(BCFile &f, BCHash &h, std::vector<U> &values, bool writing) {
    std::array<uint16_t, 16384> buffer;
    for (W pos = 0; pos < values.size();) {
        size_t n = std::min<W>(buffer.size(), values.size() - pos);
        if (writing)
            for (size_t i = 0; i < n; i++) {
                U x = values[pos + i];
                if (x >= P)
                    throw std::runtime_error("basis cache residue range");
                buffer[i] = uint16_t(x);
            }
        f.transfer(buffer.data(), 2 * n, writing);
        h.bytes(buffer.data(), 2 * n);
        if (!writing)
            for (size_t i = 0; i < n; i++) {
                if (buffer[i] >= P)
                    throw std::runtime_error("basis cache residue range");
                values[pos + i] = buffer[i];
            }
        pos += n;
    }
}
static bool bc_load(int id, const BCDigest &key) {
    auto &n = nodes[id];
    const std::string path = bc_directory + "/" + bc_hex(key) + ".bin";
    BCFile f;
    f.fd = open(path.c_str(), O_RDONLY | O_NOFOLLOW);
    if (f.fd < 0) {
        if (errno == ENOENT)
            return false;
        throw std::runtime_error("basis cache open");
    }
    auto start = std::chrono::steady_clock::now();
    int D = n.d == 1 ? 1 : 0;
    for (int c : n.child_ids)
        D += nodes[c].q;
    struct stat st{};
    W size = bc_file_bytes(D, n.q);
    if (fstat(f.fd, &st) || !S_ISREG(st.st_mode) || W(st.st_size) != size)
        throw std::runtime_error("basis cache file size");
    W magic = 0;
    BCDigest saved;
    f.transfer(&magic, 8, false);
    f.transfer(saved.data(), 32, false);
    if (magic != 0x4533323134424331ULL || saved != key)
        throw std::runtime_error("basis cache header binding");
    BCHash h;
    h.bytes(&magic, 8);
    h.bytes(key.data(), 32);
    if (basis_entries + W(D) * n.q > entry_limit)
        throw std::runtime_error("basis cache entry budget");
    if (n.D || !n.X.empty() || !n.branches.empty())
        throw std::runtime_error("basis cache dirty node");
    n.D = D;
    n.g = 1;
    for (int i = n.d - 2; i >= 0 && n.content[i] == n.content.back(); i--)
        n.g++;
    int off = 0;
    for (int c : n.child_ids) {
        n.where[nodes[c].nu] = n.branches.size();
        n.branches.push_back({c, off, norm_factor(n.nu, nodes[c].nu, n.d)});
        off += nodes[c].q;
    }
    n.X.resize(W(D) * n.q);
    n.norms.resize(n.q);
    n.inorms.resize(n.q);
    n.ambient_norms.resize(D);
    n.pivots.resize(n.q);
    for (auto *v : {&n.X, &n.norms, &n.inorms, &n.ambient_norms})
        bc_transfer_values(f, h, *v, false);
    static_assert(sizeof(int) == 4, "basis cache pivot width");
    f.transfer(n.pivots.data(), 4 * W(n.q), false);
    h.bytes(n.pivots.data(), 4 * W(n.q));
    f.transfer(saved.data(), 32, false);
    if (h.finish() != saved)
        throw std::runtime_error("basis cache checksum");
    std::vector<uint8_t> seen(D, 0);
    for (int j = 0; j < n.q; j++) {
        int p = n.pivots[j];
        if (p < 0 || p >= D || seen[p]++)
            throw std::runtime_error("basis cache pivot range");
        if (!n.norms[j] || mul(n.norms[j], n.inorms[j]) != 1)
            throw std::runtime_error("basis cache inverse norm");
    }
    if (n.d == 1) {
        if (n.ambient_norms != std::vector<U>{1})
            throw std::runtime_error("basis cache unit norm");
    } else
        for (auto b : n.branches)
            for (int j = 0; j < nodes[b.id].q; j++)
                if (n.ambient_norms[b.off + j] != mul(b.factor, nodes[b.id].norms[j]))
                    throw std::runtime_error("basis cache child norm");
    basis_entries += n.X.size();
    bc_hits++;
    bc_loaded_values += n.X.size();
    bc_bytes_read += size;
    bc_read_ns +=
        std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - start)
            .count();
    return true;
}
static void bc_store(int id, const BCDigest &key) {
    auto start = std::chrono::steady_clock::now();
    auto &n = nodes[id];
    W size = bc_file_bytes(n.D, n.q);
    {
        std::lock_guard<std::mutex> guard(bc_mutex);
        if (size > bc_limit - bc_used)
            throw std::runtime_error("basis cache disk budget");
        bc_used += size;
    }
    std::string final = bc_directory + "/" + bc_hex(key) + ".bin";
    BCFile f;
    f.temporary = final + ".part-" + std::to_string(getpid()) + "-" + std::to_string(id);
    f.fd = open(f.temporary.c_str(), O_CREAT | O_EXCL | O_WRONLY | O_NOFOLLOW, 0600);
    if (f.fd < 0) {
        f.temporary.clear();
        throw std::runtime_error("basis cache exclusive create");
    }
    W magic = 0x4533323134424331ULL;
    BCHash h;
    f.transfer(&magic, 8, true);
    h.bytes(&magic, 8);
    auto keycopy = key;
    f.transfer(keycopy.data(), 32, true);
    h.bytes(key.data(), 32);
    for (auto *v : {&n.X, &n.norms, &n.inorms, &n.ambient_norms})
        bc_transfer_values(f, h, *v, true);
    f.transfer(n.pivots.data(), 4 * W(n.q), true);
    h.bytes(n.pivots.data(), 4 * W(n.q));
    auto digest = h.finish();
    f.transfer(digest.data(), 32, true);
    if (close(f.fd)) {
        f.fd = -1;
        throw std::runtime_error("basis cache close");
    }
    f.fd = -1;
    if (link(f.temporary.c_str(), final.c_str()))
        throw std::runtime_error("basis cache publish without overwrite");
    unlink(f.temporary.c_str());
    f.temporary.clear();
    bc_writes++;
    bc_bytes_written += size;
    bc_write_ns +=
        std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - start)
            .count();
}
static void bc_build(int id) {
    if (!bc_mode) {
        build(id);
        return;
    }
    auto key = bc_key(id);
    bool eligible = nodes[id].q >= bc_minrank;
    Node original;
    if (bc_mode == 3 && eligible)
        original = nodes[id];
    if (eligible && bc_load(id, key)) {
        if (bc_mode == 3) {
            Node loaded = std::move(nodes[id]);
            nodes[id] = std::move(original);
            build(id);
            const auto &x = nodes[id];
            if (x.D != loaded.D || x.g != loaded.g || x.X != loaded.X || x.norms != loaded.norms ||
                x.inorms != loaded.inorms || x.ambient_norms != loaded.ambient_norms ||
                x.pivots != loaded.pivots)
                throw std::runtime_error("basis cache fresh comparison");
            bc_compared_values += x.X.size();
        }
    } else {
        if (eligible)
            bc_misses++;
        build(id);
        if (eligible && bc_mode == 1)
            bc_store(id, key);
    }
    bc_fingerprints[id] = bc_value_digest(id, key);
    bc_ready[id] = 1;
}
static void bc_output(std::ostream &out) {
    out << ",\"basis_cache_mode\":" << bc_mode << ",\"basis_cache_hits\":" << bc_hits
        << ",\"basis_cache_misses\":" << bc_misses << ",\"basis_cache_writes\":" << bc_writes
        << ",\"basis_cache_loaded_entries\":" << bc_loaded_values
        << ",\"basis_cache_compared_entries\":" << bc_compared_values
        << ",\"basis_cache_bytes_read\":" << bc_bytes_read
        << ",\"basis_cache_bytes_written\":" << bc_bytes_written
        << ",\"basis_cache_read_worker_seconds\":" << bc_read_ns.load() / 1.e9
        << ",\"basis_cache_write_worker_seconds\":" << bc_write_ns.load() / 1.e9;
    if (bc_lock >= 0) {
        close(bc_lock);
        bc_lock = -1;
    }
}
