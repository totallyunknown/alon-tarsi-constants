// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Odd kernel: the block traces T_nu = tr(A B D C) of odd n on the folded square/hole tower, modulo one prime
// 58957 < p < 65536. Hodge pairings of one depth are prepared in parallel (hodge_parallel.hpp); end
// types run in parallel (AT_ODD_END_WORKERS), the weighted forms of one type optionally too
// (AT_ODD_FORM_WORKERS). The tower backend (bases, local rows, whole and composed operators, end forms) is
// shared with the even kernel (../tower), with cached canonical pivot solves.
//   usage: plan output [seconds] [prime] [threads] [RSS bytes] [row workspace] [options...] (see below)
#include "../tower/guard.hpp"
#include "../tower/end_forms.cpp"
#include "hodge_parallel.hpp"
int main(int argc, char **argv) {
    if (argc < 3) {
        std::cerr
            << "plan output [seconds=60] [prime=2147483647] [threads=1] [RSS bytes=8GB] [row workspace=1GB] "
               "[dense gate mix=0] [basis block=32] [column batch=32] [scalar end=1] [compare old end=0] "
               "[verify factors=0] [allow bounded AT15 types=0] [gate mode=2] [verify gates=0] [projector "
               "swaps=1] [verify swaps=0] [factor panel=32] [verify factor sequence=0] [group rows=1] "
               "[verify group rows=0] [mix pivot rows=1] [verify mix=0] [mix image entries=auto]\n";
        return 2;
    }
    if (argc > 3)
        seconds_limit = std::stod(argv[3]);
    if (argc > 4)
        P = std::stoul(argv[4]);
    int threads = argc > 5 ? std::stoi(argv[5]) : 1;
    if (argc > 6)
        rss_limit = std::stoull(argv[6]);
    if (argc > 7)
        workspace_limit = std::stoull(argv[7]);
    if (argc > 8)
        dense_gate_mix = std::stoi(argv[8]);
    if (argc > 9)
        basis_block_size = std::stoi(argv[9]);
    entry_limit = 10000000000ULL;
    if (argc > 10)
        column_batch = std::stoi(argv[10]);
    if (argc > 11)
        scalar_end = std::stoi(argv[11]);
    if (argc > 12)
        compare_end = std::stoi(argv[12]);
    if (argc > 13)
        verify_factors = std::stoi(argv[13]);
    if (argc > 14)
        allow_component = std::stoi(argv[14]);
    if (argc > 15)
        new_gate_mode = std::stoi(argv[15]);
    if (argc > 16)
        verify_new_gates = std::stoi(argv[16]);
    if (argc > 17)
        projector_swap_mode = std::stoi(argv[17]);
    if (argc > 18)
        verify_projector_swaps = std::stoi(argv[18]);
    if (argc > 19)
        factor_panel_size = std::stoi(argv[19]);
    if (argc > 20)
        verify_factor_sequence = std::stoi(argv[20]);
    if (argc > 21)
        local_group_mode = std::stoi(argv[21]);
    if (argc > 22)
        verify_local_group = std::stoi(argv[22]);
    if (argc > 23)
        local_mix_mode = std::stoi(argv[23]);
    if (argc > 24)
        verify_local_mix = std::stoi(argv[24]);
    if (argc > 25)
        pivot_mix_override_entries = std::stoull(argv[25]);
    if (projector_swap_mode < 0 || projector_swap_mode > 1)
        throw std::runtime_error("projector swap mode");
    if (factor_panel_size < 0 || factor_panel_size > 1024 || new_gate_mode < 0 || new_gate_mode > 3 ||
        !prime_valid(P) || threads < 1 || threads > 90 || seconds_limit <= 0 || !rss_limit ||
        rss_limit > 24000000000ULL || !workspace_limit || column_batch < 1 || (!scalar_end && compare_end))
        throw std::runtime_error("invalid configuration");
    triangular_config();
    input_minor_config();
    pivot_whole_config();
    modulus_reciprocal = UINT64_MAX / P;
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
    read_shape_header(input);
    int count, k;
    input >> count;
    nodes.resize(count);
    full_basis.resize(count);
    for (int id = 0; id < count; id++) {
        Node &nd = nodes[id];
        int full;
        input >> nd.nu >> nd.d >> nd.q >> full;
        full_basis[id] = full;
        validate_shape(nd.nu, nd.d, nd.q);
        nd.content.resize(nd.d);
        for (int &x : nd.content)
            input >> x;
        input >> k;
        nd.child_ids.resize(k);
        for (int &x : nd.child_ids) {
            input >> x;
            if (x < 0 || x >= id || nodes[x].d != nd.d - 1)
                throw std::runtime_error("basis dependency");
        }
        node_ids[{nd.nu, nd.d, content_code(nd.content)}] = id;
    }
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
    input >> count;
    whole_jobs.resize(count);
    for (int i = 0; i < count; i++) {
        auto &w = whole_jobs[i];
        input >> w.node >> w.hole;
        whole_ids[{w.node, w.hole}] = i;
    }
    input >> count;
    compose_jobs.resize(count);
    for (int i = 0; i < count; i++) {
        auto &c = compose_jobs[i];
        input >> c.row >> c.target >> c.hole;
        compose_ids[{c.row, c.target, c.hole}] = i;
    }
    int n, nt;
    input >> n >> nt;
    std::vector<EndType> types(nt);
    for (auto &t : types) {
        std::string weight;
        input >> t.nu >> weight >> t.left >> t.right >> t.dl >> t.dr;
        t.weight = parse_residue(weight);
    }
    if (!input)
        throw std::runtime_error("invalid tower plan");
    bool component = n == 15 && nt >= 1 && nt <= 256 && allow_component;
    std::set<Shape> unique_types;
    for (const auto &t : types)
        if (!unique_types.insert(t.nu).second)
            throw std::runtime_error("duplicate end type");
    int end_workers = threads;
    if (const char *value = std::getenv("AT_ODD_END_WORKERS")) {
        std::string s(value);
        size_t used = 0;
        end_workers = std::stoi(s, &used);
        if (used != s.size() || end_workers < 1 || end_workers > threads)
            throw std::runtime_error("end worker count");
    }
    if (const char *value = std::getenv("AT_ODD_FORM_WORKERS")) {
        std::string v(value);
        size_t used = 0;
        form_workers = std::stoi(v, &used);
        if (used != v.size() || form_workers < 1 || form_workers > threads ||
            W(form_workers) * std::min(end_workers, nt) > W(threads))
            throw std::runtime_error("form worker count exceeds total thread budget");
    }
    started = std::chrono::steady_clock::now();
    std::string status = "incomplete", reason;
    U total = 0;
    double basis_s = 0, rows_s = 0, prepare_s = 0;
    std::ostringstream blocks;
    blocks << '[';
    std::signal(SIGINT, signal_stop);
    std::signal(SIGTERM, signal_stop);
    std::string progress_path = std::string(argv[2]) + ".progress.json";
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
        if ((n < 3 || n > 13 || !(n % 2)) && !component)
            throw std::runtime_error("target run disabled; only references or 1..256 explicit AT15 types");
        phase = 1;
        for (int depth = 1; depth <= (n + 1) / 2; depth++) {
            std::vector<int> jobs;
            for (int id = 0; id < int(nodes.size()); id++)
                if (nodes[id].d == depth)
                    jobs.push_back(id);
            std::sort(jobs.begin(), jobs.end(), [](int x, int y) { return nodes[x].q > nodes[y].q; });
            tower_jobs(jobs, threads, [](int id) {
                if (full_basis[id])
                    build(id);
                else
                    build_layout(id);
                basis_done++;
            });
        }
        basis_s = elapsed();
        if (triangular_enabled) {
            double begin = elapsed();
            triangular_cache.resize(nodes.size());
            std::set<int> needed;
            for (const auto &row : rows)
                for (int id : row.targets)
                    if (nodes[id].q >= 64)
                        needed.insert(id);
            // Ordinary and hole operators both use the same canonical pivot solve.
            for (const auto &w : whole_jobs)
                if (nodes[w.node].q >= 64)
                    needed.insert(w.node);
            std::vector<int> work(needed.begin(), needed.end());
            tower_jobs(work, threads, [](int id) { triangular_build(id); });
            triangular_prepare_seconds = elapsed() - begin;
        }
        production_phase(false, threads);
        rows_s = elapsed() - basis_s;
        phase = 3;
        for (int depth = 1; depth <= n / 2; depth++) {
            std::vector<int> jobs;
            for (int i = 0; i < int(whole_jobs.size()); i++)
                if (nodes[whole_jobs[i].node].d == depth)
                    jobs.push_back(i);
            std::sort(jobs.begin(), jobs.end(),
                      [](int x, int y) { return nodes[whole_jobs[x].node].q > nodes[whole_jobs[y].node].q; });
            tower_jobs(jobs, threads, [](int i) {
                build_whole(i);
                whole_done++;
            });
            jobs.clear();
            for (int i = 0; i < int(compose_jobs.size()); i++)
                if (nodes[compose_jobs[i].target].d == depth) {
                    // At the upper prepared hole level only B=R L is consumed by the scalar
                    // end. Building T L as well would duplicate this entire matrix product.
                    const auto &c = compose_jobs[i];
                    if (scalar_end && !compare_end && depth == n / 2 && c.hole) {
                        skipped_top_composed_entries += W(nodes[c.target].q) * nodes[rows[c.row].source].q;
                        continue;
                    }
                    jobs.push_back(i);
                }
            tower_jobs(jobs, threads, [](int i) {
                build_composed(i);
                compose_done++;
            });
        }
        triangular_retire();
        if (scalar_end) {
            std::vector<int> jobs;
            for (int i = 0; i < int(whole_jobs.size()); i++)
                if (nodes[whole_jobs[i].node].d == n / 2 && whole_jobs[i].hole)
                    jobs.push_back(i);
            tower_jobs(jobs, threads, [](int i) { build_whole_factor(i); });
            jobs.clear();
            for (int i = 0; i < int(compose_jobs.size()); i++)
                if (nodes[compose_jobs[i].target].d == n / 2 && compose_jobs[i].hole)
                    jobs.push_back(i);
            tower_jobs(jobs, threads, [](int i) {
                build_shared_factor(i);
                if (!compare_end)
                    compose_done++;
            });
            if (!compare_end) {
                for (auto &r : rows)
                    for (auto &b : r.blocks) {
                        released_local_entries += b.A.size();
                        std::vector<U>().swap(b.A);
                    }
                for (auto &c : compose_jobs)
                    if (nodes[c.target].d != n / 2 || c.hole) {
                        released_composed_entries += c.value.v.size();
                        std::vector<U>().swap(c.value.v);
                        c.value.r = c.value.c = 0;
                    }
            }
            for (auto &w : whole_jobs)
                std::vector<U>().swap(w.form.rows.v);
        }
        prepare_s = elapsed() - basis_s - rows_s;
        // Pairing recursion is prepared once before its map becomes read-only.
        // Complete block traces are retained in deterministic plan order.
        prepare_hodge_parallel(types, n, threads);
        pairings_frozen = true;
        if (scalar_end)
            for (auto &node : nodes) {
                released_basis_entries += node.X.size();
                std::vector<U>().swap(node.X);
            }
        phase = 5;
        std::vector<int> jobs(nt);
        std::vector<U> values(nt);
        std::vector<bool> finished(nt, false);
        for (int i = 0; i < nt; i++)
            jobs[i] = i;
        std::sort(jobs.begin(), jobs.end(), [&](int x, int y) {
            return W(nodes[types[x].dr].D) * nodes[types[x].left].q >
                   W(nodes[types[y].dr].D) * nodes[types[y].left].q;
        });
        std::mutex completed_mutex;
        try {
            tower_jobs(jobs, end_workers, [&](int i) {
                U value = scalar_end ? scalar_trace(types[i], n) : odd_trace(types[i], n);
                if (compare_end && value != odd_trace(types[i], n))
                    throw std::runtime_error("whole old/new type trace comparison");
                std::lock_guard<std::mutex> lock(completed_mutex);
                values[i] = value;
                finished[i] = true;
                type_done++;
            });
        } catch (...) {
            bool comma = false;
            for (int i = 0; i < nt; i++)
                if (finished[i]) {
                    if (comma)
                        blocks << ',';
                    comma = true;
                    blocks << "{\"nu\":" << types[i].nu << ",\"trace\":" << values[i] << '}';
                }
            throw;
        }
        for (int i = 0; i < nt; i++) {
            if (i)
                blocks << ',';
            blocks << "{\"nu\":" << types[i].nu << ",\"trace\":" << values[i] << '}';
            total = plus(total, mul(types[i].weight, values[i]));
        }
        if (whole_done != int(whole_jobs.size()) || compose_done != int(compose_jobs.size()) ||
            type_done != nt)
            throw std::runtime_error("incomplete tower demand");
        status = "complete";
    } catch (const std::exception &e) {
        reason = e.what();
    }
    monitor_done = true;
    monitor.join();
    if (status == "complete" && (stop_code || interrupted)) {
        status = "incomplete";
        reason = "stop requested";
    }
    blocks << ']';
    U at = 0;
    bool whole_complete = status == "complete" && !component;
    if (whole_complete) {
        at = mul(total, inv(fact[n - 1]));
        if ((n * (n - 1) / 2) & 1)
            at = minus(0, at);
    }
    W bp = 0, lp = 0, wp = 0, cp = 0;
    for (auto &nd : nodes)
        bp += nd.X.size();
    for (auto &r : rows)
        for (auto &b : r.blocks)
            lp += b.A.size();
    for (auto &w : whole_jobs)
        wp += w.value.v.size();
    for (auto &c : compose_jobs)
        cp += c.value.v.size();
    std::ostringstream out;
    out << std::setprecision(12) << "{\"shape_bits\":5,\"n\":" << n << ",\"prime\":" << P << ",\"status\":\""
        << status << "\",\"reason\":\"" << reason
        << "\",\"AT_residue\":" << (whole_complete ? std::to_string(at) : "null")
        << ",\"coefficient_residue\":" << (whole_complete ? std::to_string(total) : "null")
        << ",\"blocks\":" << blocks.str() << ",\"types_completed\":" << type_done
        << ",\"types_planned\":" << nt << ",\"basis_nodes\":" << basis_done << ",\"local_rows\":" << row_done
        << ",\"whole_operators\":" << whole_done << ",\"composed_operators\":" << compose_done
        << ",\"basis_entries\":" << bp << ",\"local_entries\":" << lp << ",\"whole_entries\":" << wp
        << ",\"composed_entries\":" << cp << ",\"pairing_entries\":" << pairing_entries
        << ",\"seconds\":" << elapsed() << ",\"basis_seconds\":" << basis_s << ",\"row_seconds\":" << rows_s
        << ",\"preparation_seconds\":" << prepare_s
        << ",\"end_seconds\":" << elapsed() - basis_s - rows_s - prepare_s
        << ",\"folded_dense_terms\":" << folded_dense_terms
        << ",\"folded_scalar_updates\":" << folded_scalar_updates << ",\"peak_rss_bytes\":" << rss_peak()
        << ",\"projector_swap_mode\":" << projector_swap_mode
        << ",\"projector_swap_evaluations\":" << projector_swap_evaluations
        << ",\"verified_projector_swaps\":" << verified_projector_swaps
        << ",\"projector_ladder_rows\":" << projector_ladder_rows
        << ",\"projector_ladder_hits\":" << projector_ladder_hits
        << ",\"projector_ladder_edges\":" << projector_ladder_edges
        << ",\"projector_ladder_updates\":" << projector_ladder_updates << ",\"gate_mode\":" << new_gate_mode
        << ",\"verified_gate_calls\":" << verified_gate_calls << ",\"new_gate_calls\":" << new_gate_calls
        << ",\"gate_transition_rows\":" << gate_transition_rows
        << ",\"gate_transition_hits\":" << gate_transition_hits
        << ",\"gate_cached_edges\":" << gate_cached_edges << ",\"gate_apply_updates\":" << gate_apply_updates
        << ",\"threads\":" << threads << ",\"rss_threshold_bytes\":" << rss_limit
        << ",\"dense_gate_mix\":" << (dense_gate_mix ? "true" : "false")
        << ",\"gate_dense_terms\":" << gate_dense_terms
        << ",\"target_runs_enabled\":false,\"target_component_probe\":" << (component ? "true" : "false")
        << ",\"scalar_end\":" << (scalar_end ? "true" : "false") << ",\"column_batch\":" << column_batch
        << ",\"old_new_type_comparison\":" << (compare_end ? "true" : "false")
        << ",\"factor_verification\":" << (verify_factors ? "true" : "false")
        << ",\"local_mix_mode\":" << local_mix_mode << ",\"local_mix_comparisons\":" << local_mix_comparisons
        << ",\"local_mix_compared_entries\":" << local_mix_compared_entries
        << ",\"pivot_mix_dense_terms\":" << pivot_mix_dense_terms
        << ",\"pivot_mix_scalar_terms\":" << pivot_mix_scalar_terms
        << ",\"pivot_mix_right_terms\":" << pivot_mix_right_terms
        << ",\"pivot_mix_old_right_terms\":" << pivot_mix_old_right_terms
        << ",\"pivot_mix_image_peak\":" << pivot_mix_image_peak
        << ",\"pivot_mix_override_entries\":" << pivot_mix_override_entries
        << ",\"pivot_mix_split_chunks\":" << pivot_mix_split_chunks
        << ",\"pivot_mix_chunks\":" << pivot_mix_chunks
        << ",\"pivot_mix_fallback_groups\":" << pivot_mix_fallback_groups
        << ",\"local_group_mode\":" << local_group_mode
        << ",\"local_group_comparisons\":" << local_group_comparisons
        << ",\"local_group_compared_entries\":" << local_group_compared_entries
        << ",\"factor_panel_size\":" << factor_panel_size
        << ",\"factor_sequence_comparisons\":" << factor_sequence_comparisons
        << ",\"factor_panels\":" << factor_panels << ",\"factor_dense_terms\":" << factor_dense_terms
        << ",\"factor_row_updates\":" << factor_row_updates
        << ",\"factor_worker_seconds\":" << double(factor_wall_nanoseconds.load()) / 1e9
        << ",\"factor_count\":" << factor_count << ",\"factor_rank_sum\":" << factor_ranks
        << ",\"factor_dimension_sum\":" << factor_dimensions << ",\"factor_sum_pivots\":" << factor_sum_pivots
        << ",\"left_rank_sum\":" << left_rank_sum << ",\"left_dimension_sum\":" << left_dimension_sum
        << ",\"scalar_form_dense_terms\":" << scalar_form_dense
        << ",\"scalar_form_updates\":" << scalar_form_updates
        << ",\"released_basis_entries\":" << released_basis_entries
        << ",\"released_local_entries\":" << released_local_entries
        << ",\"released_composed_entries\":" << released_composed_entries
        << ",\"skipped_top_composed_entries\":" << skipped_top_composed_entries
        << ",\"indexed_gate_calls\":" << indexed_gate_calls
        << ",\"indexed_gate_contexts\":" << indexed_gate_contexts
        << ",\"indexed_gate_box_peak\":" << indexed_gate_box_peak;
    out << ",\"end_workers\":" << end_workers << ",\"target_type_limit\":256";
    out << ",\"form_workers\":" << form_workers << ",\"parallel_form_calls\":" << parallel_form_calls;
    out << ",\"hodge_pairs\":" << hodge_pair_count << ",\"hodge_reverse_copies\":" << hodge_reverse_copies
        << ",\"hodge_released_entries\":" << hodge_released_entries
        << ",\"hodge_workspace_peak\":" << hodge_workspace_peak
        << ",\"hodge_seconds\":" << hodge_parallel_seconds << ",\"hodge_dense_terms\":" << hodge_dense_terms;
    out << ",\"hodge_verified_entries\":" << hodge_verified_entries;
    input_minor_output(out);
    triangular_output(out);
    pivot_whole_output(out);
    out << "}\n";
    atomic_text(argv[2], out.str());
    std::cout << status << " n " << n << " types " << type_done << "/" << nt << " seconds " << elapsed()
              << " reason " << reason << std::endl;
    return status == "complete" ? 0 : 3;
}
