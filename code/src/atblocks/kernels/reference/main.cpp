// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Bounded whole AT evaluation. Completed primes are durable result checkpoints;
// progress files and stopped runs are explicitly not CRT inputs.
#include <atomic>
#include <csignal>
static void production_guard();
#define ATBLOCKS_EXTRA_CHECK production_guard
#include "whole.cpp"
#include <condition_variable>
#include <cstdio>
#include <iomanip>
#include <sstream>

static std::atomic<int> stop_code{0}, phase{0}, basis_done{0}, row_done{0}, type_done{0};
static volatile std::sig_atomic_t interrupted = 0;
static W rss_limit = 24000000000ULL, workspace_limit = 2000000000ULL, reservation_peak = 0;
static std::atomic<bool> monitor_done{false};
static void signal_stop(int signum) {
    interrupted = signum;
}
static void production_guard() {
    if (interrupted)
        throw std::runtime_error("signal stop");
    if (stop_code.load(std::memory_order_relaxed) == 1)
        throw std::runtime_error("RSS budget");
    if (stop_code.load(std::memory_order_relaxed) == 2)
        throw std::runtime_error("monitor IO");
}
static W rss_peak() {
    struct rusage usage{};
    if (getrusage(RUSAGE_SELF, &usage))
        throw std::runtime_error("rusage unavailable");
    W bytes = usage.ru_maxrss;
#ifndef __APPLE__
    bytes *= 1024;
#endif
    return bytes;
}
static void atomic_text(const std::string &path, const std::string &value) {
    std::string temp = path + ".tmp";
    std::ofstream out(temp);
    out << value;
    out.close();
    if (!out || std::rename(temp.c_str(), path.c_str()))
        throw std::runtime_error("atomic output IO");
}
static void progress(const std::string &path, int n, int nb, int nr, int nt) {
    std::ostringstream out;
    out << std::setprecision(12)
        << "{\"diagnostic_only\":true,\"resume_unit\":\"completed_prime\",\"n\":" << n << ",\"prime\":" << P
        << ",\"phase\":" << phase.load() << ",\"bases_done\":" << basis_done.load()
        << ",\"bases_planned\":" << nb << ",\"rows_done\":" << row_done.load() << ",\"rows_planned\":" << nr
        << ",\"types_done\":" << type_done.load() << ",\"types_planned\":" << nt
        << ",\"seconds\":" << elapsed() << ",\"peak_rss_bytes\":" << rss_peak()
        << ",\"stop_code\":" << stop_code.load() << ",\"signal\":" << interrupted << "}\n";
    atomic_text(path, out.str());
}
static W dense_payload(int m, int n, int k) {
    return W(4) * m * n + W(24) * (W(m) * k + W(k) * n + W(m) * n);
}
static W row_payload(int id) {
    const Row &r = rows[id];
    const Node &src = nodes[r.source];
    if (src.d == 1)
        return 0;
    W z = 0, peak = 0;
    std::unordered_map<U, bool> wanted;
    for (int t : r.targets) {
        const Node &out = nodes[t];
        z += W(out.D) * src.q;
        peak = std::max(peak, dense_payload(out.q, src.q, out.D));
        for (auto b : out.branches)
            wanted[nodes[b.id].nu] = true;
    }
    for (int c : src.child_ids) {
        auto ri = row_ids.find({c, r.mask & ((1 << (src.d - 1)) - 1)});
        if (ri == row_ids.end())
            continue;
        for (int t : rows[ri->second].targets)
            if (wanted.count(nodes[t].nu))
                peak = std::max(peak, dense_payload(nodes[t].q, src.q, nodes[c].q));
    }
    return 4 * z + peak;
}
static void production_phase(bool basis, int threads) {
    const int count = basis ? nodes.size() : rows.size();
    phase = basis ? 1 : 2;
    for (int depth = 1; depth <= 8; depth++) {
        std::vector<int> jobs;
        std::vector<W> priority(count), payload(count);
        for (int id = 0; id < count; id++)
            if ((basis ? nodes[id].d : nodes[rows[id].source].d) == depth) {
                jobs.push_back(id);
                if (basis) {
                    W D = 0;
                    for (int c : nodes[id].child_ids)
                        D += nodes[c].q;
                    priority[id] = D * nodes[id].q * nodes[id].q;
                } else {
                    payload[id] = row_payload(id);
                    if (payload[id] > workspace_limit)
                        throw std::runtime_error("single row array admission budget");
                    for (int t : rows[id].targets)
                        priority[id] += W(nodes[rows[id].source].q) * nodes[t].q * nodes[t].D;
                }
            }
        std::stable_sort(jobs.begin(), jobs.end(), [&](int x, int y) { return priority[x] > priority[y]; });
        std::mutex mutex;
        std::condition_variable changed;
        size_t next = 0;
        W reserved = 0;
        bool failed = false;
        std::string reason;
        auto worker = [&]() {
            for (;;) {
                int id;
                W bytes;
                {
                    std::unique_lock<std::mutex> lock(mutex);
                    if (failed || next == jobs.size())
                        break;
                    id = jobs[next++];
                    bytes = payload[id];
                    changed.wait(lock, [&]() { return failed || bytes <= workspace_limit - reserved; });
                    if (failed)
                        break;
                    reserved += bytes;
                    reservation_peak = std::max(reservation_peak, reserved);
                }
                reset_work();
                try {
                    check();
                    if (basis)
                        build(id);
                    else
                        local(id);
                    std::lock_guard<std::mutex> lock(mutex);
                    auto &s = phase_stats;
                    s.basis += basis_entries;
                    s.local += local_entries;
                    s.fe += fe_edges;
                    s.swaps += swap_entries;
                    s.gates += gate_entries;
                    s.requests += gate_requests;
                    s.hits += gate_cache_hits;
                    s.blas += blas_calls;
                    s.terms += blas_terms;
                    s.peak_fe = std::max(s.peak_fe, fe_edges);
                    s.peak_swaps = std::max(s.peak_swaps, swap_entries);
                    s.peak_gates = std::max(s.peak_gates, gate_live_peak);
                    s.peak_z = std::max(s.peak_z, peak_intermediate);
                    if (basis)
                        basis_done++;
                    else
                        row_done++;
                } catch (const std::exception &e) {
                    std::lock_guard<std::mutex> lock(mutex);
                    if (reason.empty())
                        reason = e.what();
                    failed = true;
                }
                reset_work();
                {
                    std::lock_guard<std::mutex> lock(mutex);
                    reserved -= bytes;
                }
                changed.notify_all();
            }
        };
        std::vector<std::thread> pool;
        for (int i = 0; i < std::min<int>(threads, jobs.size()); i++)
            pool.emplace_back(worker);
        for (auto &t : pool)
            t.join();
        std::cout << (basis ? "basis" : "rows") << " depth " << depth << " completed "
                  << (basis ? basis_done.load() : row_done.load()) << "/" << count << " seconds " << elapsed()
                  << std::endl;
        if (!reason.empty())
            throw std::runtime_error(reason);
        check();
    }
}
static bool prime_valid(U p) {
    if (p < 67 || p > 2147483647 || !(p & 1))
        return false;
    for (U d = 3; W(d) * d <= p; d += 2)
        if (p % d == 0)
            return false;
    return true;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        std::cerr << "plan output [seconds] [entries] [prime] [threads] [row_array_bytes] "
                     "[rss_threshold_bytes] [allow_target]\n";
        return 2;
    }
    if (argc > 3)
        seconds_limit = std::stod(argv[3]);
    if (argc > 4)
        entry_limit = std::stoull(argv[4]);
    if (argc > 5)
        P = std::stoul(argv[5]);
    int threads = argc > 6 ? std::stoi(argv[6]) : 1;
    if (argc > 7)
        workspace_limit = std::stoull(argv[7]);
    if (argc > 8)
        rss_limit = std::stoull(argv[8]);
    bool allow_target = argc > 9 && std::stoi(argv[9]);
    if (threads < 1 || threads > 90 || !prime_valid(P) || seconds_limit < 0 || rss_limit == 0)
        throw std::runtime_error("invalid runtime configuration");
    transient_gates = true;
    fact[0] = 1;
    for (int i = 1; i < 64; i++)
        fact[i] = mul(fact[i - 1], i);
    for (int i = 0; i < 64; i++)
        ifact[i] = inv(fact[i]);
    for (int i = 1; i < 128; i++)
        small_inv[i] = inv(i);
    unit.nu = 0;
    unit.d = 0;
    unit.q = 1;
    unit.X = {1};
    unit.norms = {1};
    unit.inorms = {1};
    std::ifstream input(argv[1]);
    int count, k, unused;
    input >> count;
    nodes.resize(count);
    for (int id = 0; id < count; id++) {
        Node &n = nodes[id];
        input >> n.nu >> n.d >> n.q;
        n.content.resize(n.d);
        for (int &x : n.content)
            input >> x;
        input >> k;
        n.child_ids.resize(k);
        for (int &x : n.child_ids) {
            input >> x;
            if (x >= id || x < 0 || nodes[x].d != n.d - 1)
                throw std::runtime_error("basis dependency");
        }
        node_ids[{n.nu, n.d, content_code(n.content)}] = id;
    }
    input >> k;
    for (int i = 0; i < k; i++)
        input >> unused;
    input >> count;
    rows.resize(count);
    for (int id = 0; id < count; id++) {
        Row &r = rows[id];
        input >> r.source >> r.mask >> k;
        r.targets.resize(k);
        for (int &t : r.targets) {
            input >> t;
            r.where[nodes[t].nu] = t;
        }
        row_ids[{r.source, r.mask}] = id;
    }
    input >> k;
    for (int i = 0; i < k; i++)
        input >> unused;
    int n, both, nt;
    input >> n >> both >> nt;
    std::vector<EndType> types(nt);
    for (auto &t : types) {
        std::string w;
        input >> t.nu >> w >> t.left >> t.right >> t.dl >> t.dr;
        t.weight = parse_residue(w);
    }
    if (!input)
        throw std::runtime_error("whole plan");
    started = std::chrono::steady_clock::now();
    std::string status = "complete", reason;
    std::vector<U> traces;
    U total = 0;
    double basis_seconds = 0, row_seconds = 0, end_start = 0;
    std::ostringstream blocks;
    blocks << '[';
    std::string progress_path = std::string(argv[2]) + ".progress.json";
    std::signal(SIGINT, signal_stop);
    std::signal(SIGTERM, signal_stop);
    std::thread monitor([&]() {
        int tick = 0;
        while (!monitor_done.load()) {
            try {
                if (rss_peak() > rss_limit)
                    stop_code = 1;
                if (tick++ % 10 == 0)
                    progress(progress_path, n, nodes.size(), rows.size(), nt);
            } catch (...) {
                stop_code = 2;
            }
            std::this_thread::sleep_for(std::chrono::milliseconds(100));
        }
    });
    try {
        if (n < 3 || n > 14 || (n > 12 && !allow_target))
            throw std::runtime_error("target run disabled");
        if (rss_peak() > rss_limit)
            stop_code = 1;
        check();
        W bp = 0, rp = 0;
        for (const auto &node : nodes) {
            W D = node.d == 1 ? 1 : 0;
            for (int c : node.child_ids)
                D += nodes[c].q;
            bp += D * node.q;
        }
        for (const auto &r : rows)
            for (int t : r.targets)
                rp += W(nodes[r.source].q) * nodes[t].q;
        if (bp > entry_limit || rp > entry_limit)
            throw std::runtime_error("planned persistent entry budget");
        production_phase(true, threads);
        basis_seconds = elapsed();
        production_phase(false, threads);
        row_seconds = elapsed() - basis_seconds;
        basis_entries = phase_stats.basis;
        local_entries = phase_stats.local;
        blas_calls = phase_stats.blas;
        blas_terms = phase_stats.terms;
        end_start = elapsed();
        phase = 3;
        int a = n / 2, b = (n + 1) / 2, m = n % 2 ? n - 1 : n;
        for (const auto &t : types) {
            check();
            U value;
            Matrix JA, JD;
            if (n % 2) {
                const Matrix &C = whole_block(t.nu, b, a, false);
                Matrix B = transpose(C);
                Node &L = nodes[t.left];
                Node &R = nodes[t.right];
                for (int i = 0; i < B.r; i++)
                    for (int j = 0; j < B.c; j++)
                        B.v[W(i) * B.c + j] = mul(B.v[W(i) * B.c + j], mul(R.norms[j], L.inorms[i]));
                if (both && B.v != whole_block(t.nu, a, b, false).v)
                    throw std::runtime_error("rectangle adjunction");
                JA = pairing(t.left, t.dl, m);
                JD = pairing(t.right, t.dr, m);
                Matrix A = dual_action(whole_block(nodes[t.dl].nu, a, a, true), JA);
                Matrix D = dual_action(whole_block(nodes[t.dr].nu, b, b, true), JD);
                value = trace(multiply(multiply(multiply(A, B), D), C));
            } else {
                const Matrix &H = whole_block(t.nu, a, a, false);
                const Matrix &K = whole_block(nodes[t.dl].nu, a, a, false);
                JA = pairing(t.left, t.dl, m);
                Matrix dual = dual_action(K, JA);
                Node &V = nodes[t.left];
                for (int i = 0; i < H.r; i++)
                    for (int j = 0; j < H.c; j++)
                        if (mul(V.norms[i], H.v[W(i) * H.c + j]) != mul(H.v[W(j) * H.c + i], V.norms[j]))
                            throw std::runtime_error("theta self adjunction");
                Matrix product = multiply(dual, H);
                value = trace(multiply(product, product));
            }
            total = plus(total, mul(t.weight, (n % 2 || !(a & 1)) ? value : minus(0, value)));
            traces.push_back(value);
            if (type_done.load())
                blocks << ',';
            blocks << "{\"nu\":" << t.nu << ",\"trace\":" << value;
            blocks << '}';
            type_done++;
        }
        check();
        if (basis_done != int(nodes.size()) || row_done != int(rows.size()) || type_done != nt)
            throw std::runtime_error("incomplete dependency graph");
    } catch (const std::exception &e) {
        status = "stopped";
        reason = e.what();
    }
    monitor_done = true;
    monitor.join();
    if (status == "complete" && (stop_code || interrupted)) {
        status = "stopped";
        reason = stop_code == 1 ? "RSS budget" : interrupted ? "signal stop" : "monitor IO";
    }
    blocks << ']';
    phase = status == "complete" ? 4 : 5;
    progress(progress_path, n, nodes.size(), rows.size(), nt);
    double seconds = elapsed();
    struct rusage usage{};
    getrusage(RUSAGE_SELF, &usage);
    U at = 0;
    if (status == "complete") {
        U divisor = fact[n - 1];
        if (n % 2 == 0)
            divisor = mul(divisor, fact[n]);
        at = mul(total, inv(divisor));
        if ((n * (n - 1) / 2) & 1)
            at = minus(0, at);
    }
    std::ostringstream out;
    out << std::setprecision(12) << "{\"n\":" << n << ",\"prime\":" << P << ",\"status\":\"" << status
        << "\",\"reason\":\"" << reason << "\",\"resume_unit\":\"completed_prime\",\"coefficient_residue\":"
        << (status == "complete" ? std::to_string(total) : "null")
        << ",\"AT_residue\":" << (status == "complete" ? std::to_string(at) : "null")
        << ",\"blocks\":" << blocks.str() << ",\"threads\":" << threads
        << ",\"rss_threshold_bytes\":" << rss_limit
        << ",\"rss_poll_ms\":100,\"row_array_budget_bytes\":" << workspace_limit
        << ",\"peak_reserved_row_arrays\":" << reservation_peak << ",\"bases_completed\":" << basis_done
        << ",\"bases_planned\":" << nodes.size() << ",\"rows_completed\":" << row_done
        << ",\"rows_planned\":" << rows.size() << ",\"types_completed\":" << type_done
        << ",\"types_planned\":" << nt << ",\"seconds\":" << seconds << ",\"basis_seconds\":" << basis_seconds
        << ",\"row_seconds\":" << row_seconds
        << ",\"whole_seconds\":" << (end_start ? seconds - end_start : 0)
        << ",\"selection_seconds\":" << selection_seconds << ",\"pairing_seconds\":" << pairing_seconds
        << ",\"block_seconds_including_selection\":" << block_seconds
        << ",\"basis_entries\":" << phase_stats.basis << ",\"local_entries\":" << phase_stats.local
        << ",\"selection_entries\":" << selection_entries << ",\"pairing_entries\":" << pairing_entries
        << ",\"end_entries\":" << end_entries << ",\"path_multiply_terms\":" << path_products
        << ",\"gate_requests\":" << phase_stats.requests << ",\"FE_edges\":" << phase_stats.fe
        << ",\"basis_swap_entries\":" << phase_stats.swaps << ",\"blas_calls\":" << blas_calls
        << ",\"blas_terms\":" << blas_terms << ",\"peak_rss_bytes\":" << rss_peak()
        << ",\"user_cpu_seconds\":" << usage.ru_utime.tv_sec + usage.ru_utime.tv_usec * 1e-6
        << ",\"system_cpu_seconds\":" << usage.ru_stime.tv_sec + usage.ru_stime.tv_usec * 1e-6 << "}\n";
    atomic_text(argv[2], out.str());
    std::cout << status << " " << reason << " n " << n << " types " << type_done << "/" << nt << " seconds "
              << seconds;
    if (status == "complete")
        std::cout << " AT residue " << at;
    std::cout << std::endl;
    return status == "complete" ? 0 : 3;
}
