// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Experimental same-process scratch storage for immutable packed factors.
// Arithmetic and factor coordinates are unchanged. A fresh file is required;
// files are never accepted as restart inputs or shared between prime fields.
#include <fcntl.h>
#include <unistd.h>
#include <cerrno>
#include <array>
#include <CommonCrypto/CommonDigest.h>

struct FactorSpoolRecord {
    int row = -1, original = -1, target = -1;
    W offset = 0, values = 0;
    std::array<unsigned char, CC_SHA256_DIGEST_LENGTH> digest{};
};
static int factor_spool_fd = -1;
static bool factor_spool_enabled = false, factor_spool_verify = false;
static W factor_spool_limit = 0, factor_spool_bytes = 0, factor_spool_written = 0;
static W factor_spool_read = 0, factor_spool_loaded = 0, factor_spool_verified = 0;
static W factor_spool_peak_input = 0;
static double factor_spool_write_seconds = 0, factor_spool_read_seconds = 0;
static std::vector<std::vector<FactorSpoolRecord>> factor_spool_records;
static std::vector<bool> factor_spool_shared_present;
static std::set<std::pair<int, int>> factor_spool_hodge_present;
static std::mutex factor_spool_mutex;

static auto factor_spool_digest(const std::vector<uint16_t> &v) {
    std::array<unsigned char, CC_SHA256_DIGEST_LENGTH> result{};
    CC_SHA256_CTX context;
    CC_SHA256_Init(&context);
    const auto *p = reinterpret_cast<const unsigned char *>(v.data());
    W bytes = 2 * W(v.size());
    while (bytes) {
        W n = std::min<W>(bytes, 1ULL << 30);
        CC_SHA256_Update(&context, p, CC_LONG(n));
        p += n;
        bytes -= n;
    }
    CC_SHA256_Final(result.data(), &context);
    return result;
}
static void factor_spool_io(bool writing, void *data, W bytes, W offset) {
    auto *p = static_cast<unsigned char *>(data);
    while (bytes) {
        check();
        size_t n = size_t(std::min<W>(bytes, 1ULL << 30));
        ssize_t got = writing ? pwrite(factor_spool_fd, p, n, off_t(offset))
                              : pread(factor_spool_fd, p, n, off_t(offset));
        if (got < 0 && errno == EINTR)
            continue;
        if (got <= 0)
            throw std::runtime_error(writing ? "factor spool write failed"
                                             : "factor spool truncated/read failed");
        p += got;
        offset += W(got);
        bytes -= W(got);
    }
}
static void factor_spool_config(bool compare_upper) {
    const char *path = std::getenv("AT_FACTOR_SPOOL_PATH");
    if (!path)
        return;
    const char *limit = std::getenv("AT_FACTOR_SPOOL_BYTES");
    if (!*path || !limit || !global_enabled || !packed_reads_requested || verify_coarse_cache ||
        compare_upper || align_lower)
        throw std::runtime_error("factor spool configuration");
    factor_spool_limit = std::stoull(limit);
    if (!factor_spool_limit || factor_spool_limit > W(INT64_MAX))
        throw std::runtime_error("factor spool byte limit");
    factor_spool_verify =
        std::getenv("AT_FACTOR_SPOOL_VERIFY") && std::string(std::getenv("AT_FACTOR_SPOOL_VERIFY")) == "1";
    factor_spool_records.resize(nodes.size());
    factor_spool_shared_present.assign(compose_jobs.size(), false);
    factor_spool_fd = open(path, O_CREAT | O_EXCL | O_RDWR, 0600);
    if (factor_spool_fd < 0)
        throw std::runtime_error("factor spool requires a fresh writable file");
    factor_spool_enabled = true;
}
static std::vector<uint16_t> &factor_spool_vector(const FactorSpoolRecord &r) {
    return r.original < 0 ? packed_shared.at(compose_ids.at({r.row, r.target, false}))
                          : packed_hodge.at({r.original, r.target});
}
static void factor_spool_store(int row, int original, int target) {
    if (!factor_spool_enabled)
        return;
    FactorSpoolRecord record;
    record.row = row;
    record.original = original;
    record.target = target;
    auto &v = factor_spool_vector(record);
    if (v.empty())
        return;
    if (v.size() != v.capacity())
        throw std::runtime_error("factor spool packed capacity");
    record.values = v.size();
    record.digest = factor_spool_digest(v);
    double start = elapsed();
    std::lock_guard<std::mutex> lock(factor_spool_mutex);
    W bytes = 2 * record.values;
    if (bytes > factor_spool_limit - factor_spool_bytes)
        throw std::runtime_error("factor spool disk budget");
    record.offset = factor_spool_bytes;
    factor_spool_io(true, v.data(), bytes, record.offset);
    if (factor_spool_verify) {
        std::vector<uint16_t> check_values(v.size());
        factor_spool_io(false, check_values.data(), bytes, record.offset);
        if (check_values != v)
            throw std::runtime_error("factor spool direct roundtrip mismatch");
        factor_spool_verified += v.size();
    }
    factor_spool_bytes += bytes;
    factor_spool_written++;
    factor_spool_records.at(target).push_back(record);
    if (original < 0) {
        int id = compose_ids.at({row, target, false});
        if (factor_spool_shared_present[id])
            throw std::runtime_error("factor spool duplicate shared");
        factor_spool_shared_present[id] = true;
        packed_shared_bytes -= bytes;
    } else {
        if (!factor_spool_hodge_present.insert({original, target}).second)
            throw std::runtime_error("factor spool duplicate Hodge");
        packed_hodge_bytes -= bytes;
    }
    std::vector<uint16_t>().swap(v);
    factor_spool_write_seconds += elapsed() - start;
}
static bool factor_spool_has_shared(int id) {
    return factor_spool_enabled && factor_spool_shared_present.at(id);
}
static bool factor_spool_has_hodge(std::pair<int, int> key) {
    return factor_spool_enabled && factor_spool_hodge_present.count(key);
}
static W factor_spool_input_bytes(int zid) {
    W bytes = 0;
    for (const auto &r : factor_spool_records.at(zid))
        bytes += 2 * r.values;
    return bytes;
}
static void factor_spool_load(int zid) {
    double start = elapsed();
    W live = 0;
    for (const auto &r : factor_spool_records.at(zid)) {
        auto &v = factor_spool_vector(r);
        if (!v.empty())
            throw std::runtime_error("factor spool double load");
        v.resize(r.values);
        if (v.capacity() != r.values)
            throw std::runtime_error("factor spool loaded capacity");
        factor_spool_io(false, v.data(), 2 * r.values, r.offset);
        if (factor_spool_digest(v) != r.digest)
            throw std::runtime_error("factor spool checksum mismatch");
        for (auto x : v)
            if (x >= P)
                throw std::runtime_error("factor spool noncanonical residue");
        if (r.original < 0)
            packed_shared_bytes += 2 * r.values;
        else
            packed_hodge_bytes += 2 * r.values;
        live += 2 * r.values;
        factor_spool_read += 2 * r.values;
        factor_spool_loaded++;
    }
    factor_spool_peak_input = std::max(factor_spool_peak_input, live);
    factor_spool_read_seconds += elapsed() - start;
}
static void factor_spool_output(std::ostream &out) {
    out << ",\"factor_spool_enabled\":" << (factor_spool_enabled ? "true" : "false")
        << ",\"factor_spool_bytes\":" << factor_spool_bytes
        << ",\"factor_spool_factors_written\":" << factor_spool_written
        << ",\"factor_spool_bytes_read\":" << factor_spool_read
        << ",\"factor_spool_factors_loaded\":" << factor_spool_loaded
        << ",\"factor_spool_direct_verified_entries\":" << factor_spool_verified
        << ",\"factor_spool_peak_input_bytes\":" << factor_spool_peak_input
        << ",\"factor_spool_write_worker_seconds\":" << factor_spool_write_seconds
        << ",\"factor_spool_read_seconds\":" << factor_spool_read_seconds;
    if (factor_spool_fd >= 0) {
        close(factor_spool_fd);
        factor_spool_fd = -1;
    }
}
