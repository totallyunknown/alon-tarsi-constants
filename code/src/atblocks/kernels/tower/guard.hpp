// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Cached exact canonical pivot solves in the odd tower.
// Runtime guards and row scheduler.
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
    std::unordered_map<Shape, bool> wanted;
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
