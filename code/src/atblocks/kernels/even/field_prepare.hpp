// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#include <malloc/malloc.h>
// Prepare all reusable lower data of a plan, without upper selection or traces.
// Canonical top-source bases and target forms are exported and retired singly.
static bool field_prepare_requested = false, field_prepare_finished = false;
static W field_prepare_bases = 0, field_prepare_sources = 0, field_prepare_rows = 0, field_prepare_wholes = 0,
         field_prepare_targets = 0, field_prepare_composed = 0;
static W field_prepare_released_bytes = 0, field_prepare_expected_bases = 0, field_prepare_expected_rows = 0,
         field_prepare_expected_wholes = 0;
static double field_prepare_basis_seconds = 0, field_prepare_operator_seconds = 0;
static int field_target_workers = 1;
static int field_source_workers = 1;
static W field_source_work_peak = 0;
static double field_source_seconds = 0;
static bool field_source_serial_fallback = false;
// The existing late-source four-buffer envelope, now including the source
// itself because it is exported and retired inside the same bounded job.
static W field_source_weight(int id) {
    const auto &z = nodes[id];
    W D = 0, q = z.q, b = std::min<W>(q, std::max(1, basis_block_size)), child = 0, grand = 1;
    for (int c : z.child_ids) {
        D += nodes[c].q;
        child = std::max<W>(child, nodes[c].q);
        if (lazy_basis_nodes[c] || !bc_ready[c])
            throw std::runtime_error("field source child dependency");
        for (int g : nodes[c].child_ids)
            grand = std::max<W>(grand, nodes[g].q);
    }
    auto dense = [](W m, W n, W k) {
        return sizeof(U) * m * n + 4 * sizeof(double) * (m * k + k * n + m * n);
    };
    W Y = sizeof(U) * D * b;
    W scratch = sizeof(U) * D + std::max({Y + sizeof(U) * grand * b + dense(child, b, grand),
                                          Y + sizeof(U) * (D * q + q * b) + dense(D, b, q),
                                          Y + sizeof(U) * (4 * b * b + 4 * b) + dense(D, b, b)});
    if (basis_panel_verify)
        scratch += sizeof(U) * (D * q + 2 * D + 8 * q);
    return scratch + sizeof(U) * (D * q + 2 * D + 8 * q) + sizeof(int) * 2 * q + 128 * z.child_ids.size() +
           33558528;
}
static W field_target_work_peak = 0;
static double field_target_seconds = 0;
// Named temporary-array envelope only; persistent lower data and allocator
// overhead remain protected by the existing native RSS watchdog.
static W field_target_weight(int wid) {
    const auto &z = nodes[whole_jobs[wid].node];
    W q = z.q, D = z.D, p = std::max(128, principal_panel_size);
    return 192 * q * q + 64 * D * q + 128 * p * q + 33554432;
}
static W field_trim_calls = 0, field_trim_released = 0, field_trim_mark = 0, field_trim_max_live = 0,
         field_trim_max_allocated = 0;
static double field_trim_seconds = 0;
static void field_prepare_trim(bool force = false) {
    if (!force && field_prepare_released_bytes - field_trim_mark < 67108864)
        return;
    malloc_statistics_t stats{};
    malloc_zone_statistics(nullptr, &stats);
    field_trim_max_live = std::max<W>(field_trim_max_live, stats.size_in_use);
    field_trim_max_allocated = std::max<W>(field_trim_max_allocated, stats.size_allocated);
    double begin = elapsed();
    field_trim_released += malloc_zone_pressure_relief(nullptr, 0);
    field_trim_seconds += elapsed() - begin;
    field_trim_mark = field_prepare_released_bytes;
    field_trim_calls++;
}
static void field_prepare_config(bool reference) {
    if (const char *s = std::getenv("AT_FIELD_PREPARE")) {
        std::string v = s;
        if (v != "0" && v != "1")
            throw std::runtime_error("field preparation mode");
        field_prepare_requested = v == "1";
    }
    if (!field_prepare_requested)
        return;
    if (reference || bc_mode != 1 || pc_mode != 1 || bc_minrank > 2 || pc_cache_composed || align_lower)
        throw std::runtime_error("field preparation cache configuration");
}
static void field_prepare_free(std::vector<U> &v) {
    field_prepare_released_bytes += sizeof(U) * v.capacity();
    std::vector<U>().swap(v);
}
static void field_prepare_free_source(int id) {
    auto &z = nodes[id];
    field_prepare_free(z.X);
    field_prepare_free(z.norms);
    field_prepare_free(z.inorms);
    field_prepare_free(z.ambient_norms);
    field_prepare_released_bytes += sizeof(int) * z.pivots.capacity();
    std::vector<int>().swap(z.pivots);
}
static void field_prepare_demand(int n) {
    pc_key_plan(n, false);
    demand_closure_rows.assign(rows.size(), 0);
    demand_closure_wholes.assign(whole_jobs.size(), 0);
    demand_closure_composed.assign(compose_jobs.size(), 0);
    std::function<void(int)> row = [&](int rid) {
        if (demand_closure_rows.at(rid))
            return;
        demand_closure_rows[rid] = 1;
        if (pc_cut_row(rid))
            return;
        const auto &r = rows[rid];
        const auto &src = nodes[r.source];
        if (src.d == 1)
            return;
        for (int c : src.child_ids) {
            auto it = row_ids.find({c, r.mask & ((1 << (src.d - 1)) - 1)});
            if (it != row_ids.end())
                row(it->second);
        }
    };
    std::function<void(int)> whole = [&](int wid) {
        if (demand_closure_wholes.at(wid))
            return;
        demand_closure_wholes[wid] = 1;
        if (pc_cut_whole(wid))
            return;
        const auto &w = whole_jobs[wid];
        const auto &z = nodes[w.node];
        if (w.hole)
            throw std::runtime_error("field preparation only J");
        if (z.d == 1)
            return;
        for (int child : z.child_ids) {
            int rid = row_ids.at({child, (1 << (z.d - 1)) - 1});
            row(rid);
            for (int t : rows[rid].targets) {
                whole(whole_ids.at({t, false}));
                demand_closure_composed.at(compose_ids.at({rid, t, false})) = 1;
            }
        }
    };
    for (int r = 0; r < int(rows.size()); r++)
        if (nodes[rows[r].source].d < n / 2 - 1) {
            row(r);
            field_prepare_expected_rows++;
        }
    for (int w = 0; w < int(whole_jobs.size()); w++)
        if (nodes[whole_jobs[w].node].d < n / 2) {
            whole(w);
            field_prepare_expected_wholes++;
        }
}
static void field_prepare_retire_depth(int d) {
    if (d < 1)
        return;
    for (auto &r : rows)
        if (nodes[r.source].d == d)
            for (auto &b : r.blocks)
                field_prepare_free(b.A);
    for (auto &c : compose_jobs)
        if (nodes[c.target].d == d)
            field_prepare_free(c.value.v);
    for (auto &w : whole_jobs)
        if (nodes[w.node].d == d) {
            field_prepare_free(w.value.v);
            field_prepare_free(w.form.rows.v);
        }
}
static void field_prepare_run(int n, int threads) {
    if (n < 8 || n > 16 || n % 2 || !lazy_basis_active)
        throw std::runtime_error("field preparation order");
    int top = n / 2 - 1;
    double begin = elapsed();
    phase = 1;
    field_source_workers = threads;
    if (const char *value = std::getenv("AT_FIELD_PREPARE_SOURCE_WORKERS"))
        field_source_workers = std::stoi(value);
    if (field_source_workers < 1 || field_source_workers > threads)
        throw std::runtime_error("field source worker count");
    field_target_workers = threads;
    if (const char *value = std::getenv("AT_FIELD_PREPARE_TARGET_WORKERS"))
        field_target_workers = std::stoi(value);
    if (field_target_workers < 1 || field_target_workers > threads)
        throw std::runtime_error("field target worker count");
    for (int i = 0; i < int(nodes.size()); i++)
        if (full_basis[i] && nodes[i].d <= top)
            field_prepare_expected_bases++;
    // No upper layouts, selections, Hodge matrices or endpoint forms are built.
    for (int d = 1; d <= top; d++) {
        std::vector<int> work;
        for (int i = 0; i < int(nodes.size()); i++)
            if (nodes[i].d == d && !lazy_basis_nodes[i])
                work.push_back(i);
        std::sort(work.begin(), work.end(), [](int a, int b) { return nodes[a].q > nodes[b].q; });
        tower_jobs(work, threads, [](int id) {
            reset_work();
            lazy_basis_initial(id);
            basis_done++;
            reset_work();
        });
        for (int id : work)
            if (full_basis[id])
                field_prepare_bases++;
    }
    numerical_snapshot("field_lower_bases");
    {
        double source_start = elapsed();
        std::vector<int> sources;
        std::vector<uint64_t> weights(nodes.size());
        W largest = 0;
        for (int id = 0; id < int(nodes.size()); id++)
            if (lazy_basis_nodes[id]) {
                if (nodes[id].d != top)
                    throw std::runtime_error("field preparation nonterminal lazy source");
                sources.push_back(id);
                weights[id] = field_source_weight(id);
                largest = std::max<W>(largest, weights[id]);
            }
        W committed = resident_current_rss() + 536870912;
        W budget = std::min<W>(workspace_limit, rss_limit > committed ? rss_limit - committed : 0);
        field_source_serial_fallback = field_source_workers > 1 && largest > budget;
        if (field_source_workers == 1 || field_source_serial_fallback) {
            for (int id : sources) {
                reset_work();
                check();
                lazy_basis_ensure(id);
                field_prepare_bases++;
                field_prepare_sources++;
                basis_done++;
                field_prepare_free_source(id);
                reset_work();
                field_prepare_trim(field_prepare_sources % 16 == 0);
            }
        } else {
            std::stable_sort(sources.begin(), sources.end(),
                             [&](int a, int b) { return weights[a] > weights[b]; });
            ATGlobalPool source_pool(field_source_workers);
            size_t wave_size = std::max(16, 4 * field_source_workers);
            for (size_t start = 0; start < sources.size(); start += wave_size) {
                std::vector<int> wave(sources.begin() + start,
                                      sources.begin() + std::min(sources.size(), start + wave_size));
                std::atomic<W> freed{0};
                auto result = source_pool.run(wave, weights, budget, [&](int id) {
                    reset_work();
                    check();
                    lazy_basis_ensure(id);
                    basis_done++;
                    auto &z = nodes[id];
                    W bytes = sizeof(U) * (z.X.capacity() + z.norms.capacity() + z.inorms.capacity() +
                                           z.ambient_norms.capacity()) +
                              sizeof(int) * z.pivots.capacity();
                    std::vector<U>().swap(z.X);
                    std::vector<U>().swap(z.norms);
                    std::vector<U>().swap(z.inorms);
                    std::vector<U>().swap(z.ambient_norms);
                    std::vector<int>().swap(z.pivots);
                    freed += bytes;
                    reset_work();
                });
                if (result.completed != wave.size())
                    throw std::runtime_error("parallel field source coverage");
                field_prepare_bases += result.completed;
                field_prepare_sources += result.completed;
                field_prepare_released_bytes += freed.load();
                field_source_work_peak = std::max<W>(field_source_work_peak, result.peak_reserved);
                field_prepare_trim(true);
            }
        }
        field_source_seconds = elapsed() - source_start;
    }
    if (field_prepare_bases != field_prepare_expected_bases)
        throw std::runtime_error("field preparation basis coverage");
    field_prepare_basis_seconds = elapsed() - begin;
    numerical_snapshot("field_sources_exported");
    begin = elapsed();
    field_prepare_demand(n);
    ATGlobalPool pool(threads);
    for (int d = 1; d <= top; d++) {
        phase = 2;
        std::vector<int> work;
        std::vector<uint64_t> weights(rows.size());
        if (d < top) {
            for (int r = 0; r < int(rows.size()); r++)
                if (nodes[rows[r].source].d == d && demand_closure_rows[r]) {
                    work.push_back(r);
                    weights[r] = row_payload(r);
                }
            std::sort(work.begin(), work.end(), [&](int a, int b) { return weights[a] > weights[b]; });
            auto result = pool.run(work, weights, workspace_limit, [](int r) {
                reset_work();
                check();
                pc_local(r);
                row_done++;
                reset_work();
            });
            if (result.completed != work.size())
                throw std::runtime_error("field preparation row coverage");
            reservation_peak = std::max<W>(reservation_peak, result.peak_reserved);
            field_prepare_rows += work.size();
        }
        phase = 3;
        work.clear();
        for (int w = 0; w < int(whole_jobs.size()); w++)
            if (nodes[whole_jobs[w].node].d == d && demand_closure_wholes[w])
                work.push_back(w);
        if (d < top) {
            tower_jobs(work, threads, [](int w) {
                reset_work();
                pc_whole(w);
                whole_done++;
                reset_work();
            });
            field_prepare_wholes += work.size();
        } else {
            double target_start = elapsed();
            for (int w : work)
                if (!target_minor_active[whole_jobs[w].node])
                    throw std::runtime_error("field preparation top target geometry");
            if (field_target_workers == 1) {
                for (int w : work) {
                    reset_work();
                    check();
                    pc_whole(w);
                    whole_done++;
                    field_prepare_wholes++;
                    field_prepare_targets++;
                    auto &v = whole_jobs[w];
                    field_prepare_free(v.value.v);
                    field_prepare_free(v.form.rows.v);
                    field_prepare_free(v.form.diagonal);
                    auto &piv = target_minor_pivots[v.node];
                    field_prepare_released_bytes += sizeof(int) * piv.capacity();
                    std::vector<int>().swap(piv);
                    reset_work();
                    field_prepare_trim(field_prepare_targets % 16 == 0);
                }
            } else {
                // The recipe keys and all lower dependencies are ready at this barrier.
                // Each worker owns one target, including its pivots and output arrays.
                // Global trimming and non-atomic totals are updated only after a wave.
                ATGlobalPool targets_pool(field_target_workers);
                std::vector<uint64_t> target_weights(whole_jobs.size());
                for (int w : work)
                    target_weights[w] = field_target_weight(w);
                std::sort(work.begin(), work.end(),
                          [&](int a, int b) { return target_weights[a] > target_weights[b]; });
                size_t wave_size = std::max(16, 2 * field_target_workers);
                for (size_t start = 0; start < work.size(); start += wave_size) {
                    std::vector<int> wave(work.begin() + start,
                                          work.begin() + std::min(work.size(), start + wave_size));
                    std::atomic<W> freed{0};
                    auto result = targets_pool.run(wave, target_weights, workspace_limit, [&](int w) {
                        reset_work();
                        check();
                        pc_whole(w);
                        whole_done++;
                        auto &v = whole_jobs[w];
                        auto &piv = target_minor_pivots[v.node];
                        W bytes = sizeof(U) * (v.value.v.capacity() + v.form.rows.v.capacity() +
                                               v.form.diagonal.capacity()) +
                                  sizeof(int) * piv.capacity();
                        std::vector<U>().swap(v.value.v);
                        std::vector<U>().swap(v.form.rows.v);
                        std::vector<U>().swap(v.form.diagonal);
                        std::vector<int>().swap(piv);
                        freed += bytes;
                        reset_work();
                    });
                    if (result.completed != wave.size())
                        throw std::runtime_error("parallel field target coverage");
                    field_prepare_wholes += result.completed;
                    field_prepare_targets += result.completed;
                    field_prepare_released_bytes += freed.load();
                    field_target_work_peak = std::max<W>(field_target_work_peak, result.peak_reserved);
                    field_prepare_trim(true);
                }
            }
            field_target_seconds = elapsed() - target_start;
        }
        // All rows of depth d have consumed rows d-1; all whole operators d
        // have consumed compositions d-1. No endpoint phase will read them.
        field_prepare_retire_depth(d - 1);
        if (d < top) {
            work.clear();
            for (int c = 0; c < int(compose_jobs.size()); c++)
                if (nodes[compose_jobs[c].target].d == d && demand_closure_composed[c])
                    work.push_back(c);
            tower_jobs(work, threads, [](int c) {
                reset_work();
                pc_composed(c);
                compose_done++;
                reset_work();
            });
            field_prepare_composed += work.size();
        }
        field_prepare_trim(true);
        numerical_snapshot("field_depth_" + std::to_string(d));
    }
    field_prepare_retire_depth(top);
    if (field_prepare_rows != field_prepare_expected_rows ||
        field_prepare_wholes != field_prepare_expected_wholes || phase_selection_checks ||
        !compact_requests.empty() || type_done)
        throw std::runtime_error("field preparation completeness or upper work");
    for (const auto &z : nodes)
        if (z.d == n / 2 && (!z.X.empty() || !z.branches.empty() || !z.ambient_norms.empty()))
            throw std::runtime_error("field preparation built upper layout");
    field_prepare_operator_seconds = elapsed() - begin;
    field_prepare_finished = true;
}
static void field_prepare_output(std::ostream &out) {
    out << R"(,"field_source_workers":)" << field_source_workers << R"(,"field_source_seconds":)"
        << field_source_seconds << R"(,"field_source_work_peak":)" << field_source_work_peak
        << R"(,"field_source_serial_fallback":)" << (field_source_serial_fallback ? "true" : "false");
    out << R"(,"field_target_workers":)" << field_target_workers << R"(,"field_target_work_peak":)"
        << field_target_work_peak << R"(,"field_target_seconds":)" << field_target_seconds;
    out << ",\"field_trim_calls\":" << field_trim_calls
        << ",\"field_trim_released_bytes\":" << field_trim_released
        << ",\"field_trim_seconds\":" << field_trim_seconds
        << ",\"field_trim_max_live_bytes\":" << field_trim_max_live
        << ",\"field_trim_max_allocated_bytes\":" << field_trim_max_allocated;
    out << ",\"field_prepare_requested\":" << (field_prepare_requested ? "true" : "false")
        << ",\"field_prepare_finished\":" << (field_prepare_finished ? "true" : "false")
        << ",\"field_prepare_bases\":" << field_prepare_bases
        << ",\"field_prepare_sources\":" << field_prepare_sources
        << ",\"field_prepare_rows\":" << field_prepare_rows
        << ",\"field_prepare_wholes\":" << field_prepare_wholes
        << ",\"field_prepare_targets\":" << field_prepare_targets
        << ",\"field_prepare_composed\":" << field_prepare_composed
        << ",\"field_prepare_expected_bases\":" << field_prepare_expected_bases
        << ",\"field_prepare_expected_rows\":" << field_prepare_expected_rows
        << ",\"field_prepare_expected_wholes\":" << field_prepare_expected_wholes
        << ",\"field_prepare_released_bytes\":" << field_prepare_released_bytes
        << ",\"field_prepare_basis_seconds\":" << field_prepare_basis_seconds
        << ",\"field_prepare_operator_seconds\":" << field_prepare_operator_seconds;
}
