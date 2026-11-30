// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Even kernel: the block traces T_nu = tr((Theta'_nu Theta_nu)^2) of even n = 2d in the Jackson restriction
// (m = n - 1, end types of h_d[h_d], Hodge partners as zero-weight helpers), modulo one prime
// 58957 < p < 65536. The tower backend with the small basis panel (../tower) builds the lower bases, rows and
// operators; jackson.cpp selects canonical coordinates of the upper bases instead of building them and closes
// the end forms by exact congruences. Input: an ATBLOCKS_JACKSON_J_V1 plan (atblocks/tower_plan.h).
//   usage: plan output [seconds] [prime] [threads] [RSS bytes] [row workspace] [options...] (see below)
#define ATBLOCKS_BASIS_PANEL  // the tower backend with the small basis panel
#include "../tower/guard.hpp"
#include "../tower/end_forms.cpp"
#include "jackson.cpp"
int main(int argc, char **argv) {
    if (argc < 3) {
        std::cerr << "plan output [seconds=120] [prime=65521] [threads=8] [RSS=8GB] [row workspace=2GB] "
                     "[aligned=1] [dump=0] [triangular=0] [shared scales=1] [gate mode=2] [verify gates=0] "
                     "[allow one AT16 orbit=0] [compare full upper basis=0] [projector swaps=1] [verify "
                     "swaps=0] [principal panel=0] [verify panels=0] [local mix=1] [verify mix=0] [local "
                     "group=1] [verify group=0] [mix cap=0] [square forms=0] [verify square=0]\n";
        return 2;
    }
    seconds_limit = argc > 3 ? std::stod(argv[3]) : 120;
    P = argc > 4 ? std::stoul(argv[4]) : 65521;
    int threads = argc > 5 ? std::stoi(argv[5]) : 8;
    rss_limit = argc > 6 ? std::stoull(argv[6]) : 8000000000ULL;
    workspace_limit = argc > 7 ? std::stoull(argv[7]) : 2000000000ULL;
    align_lower = argc > 8 ? std::stoi(argv[8]) : true;
    dump_forms = argc > 9 && std::stoi(argv[9]);
    if (argc > 10)
        triangular_forms = std::stoi(argv[10]);
    if (argc > 11)
        shared_gate_scales = std::stoi(argv[11]);
    if (argc > 12)
        new_gate_mode = std::stoi(argv[12]);
    if (argc > 13)
        verify_new_gates = std::stoi(argv[13]);
    if (argc > 16)
        projector_swap_mode = std::stoi(argv[16]);
    if (argc > 17)
        verify_projector_swaps = std::stoi(argv[17]);
    if (projector_swap_mode < 0 || projector_swap_mode > 1)
        throw std::runtime_error("projector swap mode");
    if (new_gate_mode < 0 || new_gate_mode > 3)
        throw std::runtime_error("gate mode");
    if (argc > 18)
        principal_panel_size = std::stoi(argv[18]);
    if (argc > 19)
        verify_principal_panels = std::stoi(argv[19]);
    if (argc > 20)
        local_mix_mode = std::stoi(argv[20]);
    if (argc > 21)
        verify_local_mix = std::stoi(argv[21]);
    if (argc > 22)
        local_group_mode = std::stoi(argv[22]);
    if (argc > 23)
        verify_local_group = std::stoi(argv[23]);
    if (argc > 24)
        pivot_mix_override_entries = std::stoull(argv[24]);
    if (principal_panel_size < 0 || principal_panel_size > 256)
        throw std::runtime_error("principal panel size");
    if (argc > 25)
        square_forms = std::stoi(argv[25]);
    if (argc > 26)
        verify_square_forms = std::stoi(argv[26]);
    if (sparse_gram_mode < 0 || sparse_gram_mode > 4 ||
        sparse_gram_mode && (square_forms || triangular_forms))
        throw std::runtime_error("sparse Gram configuration");
    if (stream_hodge_requested < 0 || stream_hodge_requested > 1)
        throw std::runtime_error("stream Hodge configuration");
    if (packed_reads_requested < 0 || packed_reads_requested > 1 || row_gather_mode < 0 ||
        row_gather_mode > 2)
        throw std::runtime_error("packed end configuration");
    if (end_panel < 1 || end_panel > 4096)
        throw std::runtime_error("end panel size");
    if (tiled_gram_panel < 1 || tiled_gram_panel > 4096)
        throw std::runtime_error("tiled Gram panel");
    bool component_allowed = argc > 14 && std::stoi(argv[14]);
    bool compare_upper = argc > 15 && std::stoi(argv[15]);
    if (!prime_valid(P) || P < 131 || threads < 1 || threads > 90 || seconds_limit <= 0 ||
        rss_limit > 28000000000ULL || !rss_limit || !workspace_limit)
        throw std::runtime_error("bounded reference configuration");
    entry_limit = 10000000000ULL;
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
    std::string format;
    int declared_n, coefficient_exponent, component_plan;
    input >> format >> declared_n >> coefficient_exponent >> component_plan;
    if (format != "ATBLOCKS_JACKSON_J_V1" || declared_n < 4 || declared_n > 16 || declared_n % 2 ||
        coefficient_exponent != declared_n - 1 || (component_plan != 0 && component_plan != 1))
        throw std::runtime_error("Jackson plan formulation");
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
        std::string w;
        input >> t.nu >> w >> t.left >> t.right >> t.dl >> t.dr;
        t.weight = parse_residue(w);
    }
    bool component = n == 16 && nt >= 1 && nt <= 14444 && component_allowed;
    if (!input || n != declared_n || n < 4 || n % 2 || (n > 14 && !component) ||
        bool(component_plan) != component)
        throw std::runtime_error("only even references or explicitly checked AT16 orbit");
    int contributing_types = 0;
    std::set<Shape> declared_shapes;
    for (const auto &t : types) {
        if (!declared_shapes.insert(t.nu).second || t.weight != jackson_weight(t.nu, coefficient_exponent))
            throw std::runtime_error("Jackson endpoint weight");
        const auto &left = nodes.at(t.left);
        const auto &dual = nodes.at(t.dl);
        if (t.right != t.left || t.dr != t.dl || left.nu != t.nu || dual.nu != complement(t.nu, n / 2, n) ||
            left.content != std::vector<int>(n / 2, n / 2) || dual.content != left.content)
            throw std::runtime_error("Jackson endpoint geometry");
        if (part(t.nu, 0) <= coefficient_exponent)
            contributing_types++;
        else if (part(dual.nu, 0) > coefficient_exponent)
            throw std::runtime_error("unneeded zero-weight orbit");
    }
    for (const auto &w : whole_jobs)
        if (w.hole)
            throw std::runtime_error("Jackson requires ordinary J operators");
    for (const auto &c : compose_jobs)
        if (c.hole)
            throw std::runtime_error("Jackson requires ordinary J compositions");
    for (int id = 0; id < int(nodes.size()); id++) {
        if (full_basis[id] && nodes[id].d >= n / 2)
            throw std::runtime_error("upper basis forbidden");
        if (!full_basis[id])
            nodes[id].g = nodes[id].d;
    }
    int requested_gate_mix =
        std::getenv("AT_JACKSON_DENSE_GATE_MIX") ? std::stoi(std::getenv("AT_JACKSON_DENSE_GATE_MIX")) : 1;
    if (requested_gate_mix < 0 || requested_gate_mix > 1)
        throw std::runtime_error("whole gate mix configuration");
    dense_gate_mix = requested_gate_mix;
    if (align_lower)
        throw std::runtime_error("compact kernel requires aligned=0");
    close_inverse_config();
    pair_close_config();
    wide_close_config();
    basis_panel_config();
    triangular_config();
    input_minor_config();
    pivot_whole_config();
    end_gate_config();
    gram_gate_config();
    live_batch_config();
    congruence_config();
    global_config();
    stream_wino_config();
    direct_product_config();
    if (!global_enabled || !packed_reads_requested)
        throw std::runtime_error("compact kernel requires global packed end");
    if (close_inverse_mode && (!congruence_enabled || !pair_close_enabled))
        throw std::runtime_error("closing inverses require paired congruence");
    factor_spool_config(compare_upper);
    profile_whole_jobs.resize(whole_jobs.size());
    started = std::chrono::steady_clock::now();
    std::string status = "incomplete", reason;
    double basis_s = 0, rows_s = 0, prep_s = 0;
    U total = 0;
    std::vector<U> values(nt);
    std::vector<std::string> details(nt);
    std::vector<int> rep(nt);
    std::map<Shape, int> byshape;
    for (int i = 0; i < nt; i++)
        byshape[types[i].nu] = i;
    std::vector<U> controls(nt);
    std::vector<W> control_nonzero(nt);
    double control_s = 0;
    std::vector<int> jobs;
    for (int i = 0; i < nt; i++) {
        int other = byshape.at(nodes[types[i].dl].nu);
        rep[i] = shape_less(types[other].nu, types[i].nu) ? other : i;
        if (rep[i] == i)
            jobs.push_back(i);
    }
    if (component && (jobs.empty() || jobs.size() > 7377))
        throw std::runtime_error("at most 7377 complementary AT16 orbits; numerical budgets still enforced");
    std::signal(SIGINT, signal_stop);
    std::signal(SIGTERM, signal_stop);
    std::thread monitor([&]() {
        int tick = 0;
        while (!monitor_done) {
            try {
                if (rss_peak() > rss_limit)
                    stop_code = 1;
                if (tick++ % 10 == 0)
                    progress(std::string(argv[2]) + ".progress.json", n, nodes.size(), rows.size(),
                             jobs.size());
            } catch (...) {
                stop_code = 2;
            }
            std::this_thread::sleep_for(std::chrono::milliseconds(100));
        }
    });
    try {
        bc_config();
        pc_config();
        target_minor_plan(n, compare_upper);
        lazy_basis_plan(n, compare_upper);
        field_prepare_config(compare_upper);
        if (field_prepare_requested) {
            field_prepare_run(n, threads);
            basis_s = field_prepare_basis_seconds;
            prep_s = field_prepare_operator_seconds;
            status = "prepared";
        } else {
            phase = 1;
            for (int depth = 1; depth <= n / 2; depth++) {
                std::vector<int> work;
                for (int i = 0; i < int(nodes.size()); i++)
                    if (nodes[i].d == depth)
                        work.push_back(i);
                std::sort(work.begin(), work.end(), [](int a, int b) { return nodes[a].q > nodes[b].q; });
                tower_jobs(work, threads, [](int id) {
                    lazy_basis_initial(id);
                    basis_done++;
                });
            }
            basis_s = elapsed();
            numerical_snapshot("basis");
            if (triangular_enabled) {
                double begin = elapsed();
                triangular_cache.resize(nodes.size());
                std::set<int> needed;
                for (const auto &row : rows)
                    for (int id : row.targets)
                        if (nodes[id].q >= 64 && !target_minor_active[id])
                            needed.insert(id);
                for (const auto &w : whole_jobs)
                    if (!w.hole && nodes[w.node].q >= 64 && !target_minor_active[w.node])
                        needed.insert(w.node);
                std::vector<int> work(needed.begin(), needed.end());
                tower_jobs(work, threads, [](int id) { triangular_build(id); });
                triangular_prepare_seconds = elapsed() - begin;
            }
            compact_prepare_selection(jobs, types, threads, n);
            pc_key_plan(n, compare_upper);
            demand_closure_plan(n, compare_upper);
            demand_pack_begin(n, compare_upper);
            numerical_snapshot("demand_retired");
            compact_lower_rows(n, threads);
            rows_s = elapsed() - basis_s;
            numerical_snapshot("rows");
            phase = 3;
            for (int depth = 1; depth < n / 2; depth++) {
                std::vector<int> work;
                for (int i = 0; i < int(whole_jobs.size()); i++)
                    if (nodes[whole_jobs[i].node].d == depth && demand_closure_wholes[i])
                        work.push_back(i);
                tower_jobs(work, threads, [](int i) {
                    pc_whole(i);
                    demand_top_done[whole_jobs[i].node] = 1;
                    whole_done++;
                });
                work.clear();
                for (int i = 0; i < int(compose_jobs.size()); i++)
                    if (nodes[compose_jobs[i].target].d == depth && demand_closure_composed[i])
                        work.push_back(i);
                if (depth < n / 2 - 1)
                    tower_jobs(work, threads, [](int i) {
                        pc_composed(i);
                        compose_done++;
                    });
                else {
                    std::vector<int> factors;
                    for (int i = 0; i < int(whole_jobs.size()); i++)
                        if (nodes[whole_jobs[i].node].d == depth)
                            factors.push_back(i);
                    tower_jobs(factors, threads, [](int i) {
                        if (!target_minor_active[whole_jobs[i].node])
                            build_whole_factor(i);
                    });
                    demand_top_check_factors();
                    compact_build_factors(n, threads);
                }
            }
            if (shared_gate_scales)
                for (const auto &c : compose_jobs)
                    if (nodes[c.target].d == n / 2 - 1) {
                        const Node &source = nodes[rows[c.row].source];
                        common_gate_scales[{c.row, c.target}] =
                            mul(context_scale(source.nu, nodes[c.target].nu, n / 2, n / 2 - 1),
                                norm_factor(source.nu, nodes[c.target].nu, n / 2));
                    }
            if (compare_upper) {
                double begin = elapsed();
                target_minor_reference_rows(n, threads);
                for (int i = 0; i < int(compose_jobs.size()); i++)
                    if (nodes[compose_jobs[i].target].d == n / 2 - 1) {
                        build_composed(i);
                        reset_work();
                    }
                for (int i : jobs) {
                    controls[i] = upper_basis_control(types[i], n, control_nonzero[i]);
                    reset_work();
                }
                control_s = elapsed() - begin;
            }
            triangular_retire();
            numerical_snapshot("factors");
            if (!compact_ready)
                throw std::runtime_error("compact factors not ready");
            reset_work();
            numerical_snapshot("hodge");
            if (lean_end)
                retire_hodge_inputs();
            if (square_forms) {
                square_classes.init();
                for (const auto &w : whole_jobs)
                    if (nodes[w.node].d == n / 2 - 1 && !w.hole)
                        square_weights.emplace(w.node, SquareWeights(w.form.diagonal, square_classes));
            }
            for (auto &r : rows)
                for (auto &b : r.blocks)
                    std::vector<U>().swap(b.A);
            for (auto &c : compose_jobs) {
                c.value = Matrix();
            }
            for (auto &w : whole_jobs) {
                w.value = Matrix();
                w.form.rows = Matrix();
            }
            numerical_snapshot("before_pack");
            pack_end_inputs();
            numerical_snapshot("end_ready");
            prep_s = elapsed() - basis_s - rows_s;
            phase = 4;
            std::sort(jobs.begin(), jobs.end(),
                      [&](int a, int b) { return nodes[types[a].left].q > nodes[types[b].left].q; });
            auto finish = [&](int i, U value) {
                values[i] = value;
                if (compare_upper && values[i] != controls[i])
                    throw std::runtime_error("selected versus full upper basis control");
                type_done++;
            };
            if (global_enabled)
                global_selected_jobs(jobs, types, threads, details, finish);
            else if (live_batch_enabled)
                live_selected_jobs(jobs, types, threads, details, finish);
            else
                selected_jobs(jobs, types, threads,
                              [&](int i) { finish(i, selected_trace(types[i], details[i])); });
            numerical_snapshot("end_finished");
            for (int i = 0; i < nt; i++) {
                values[i] = values[rep[i]];
                total = plus(total, mul(types[i].weight, values[i]));
            }
            status = "complete";
        }
    } catch (const std::exception &e) {
        reason = e.what();
    }
    monitor_done = true;
    monitor.join();
    if ((status == "complete" || status == "prepared") && (stop_code || interrupted)) {
        status = "incomplete";
        reason = "stop requested";
    }
    bool complete = status == "complete";
    U coeff = (n / 2) & 1 ? minus(0, total) : total;
    coeff = mul(coeff, inv(mul(fact[n / 2], fact[n / 2])));
    U at = mul(coeff, inv(fact[n - 1]));
    if ((n * (n - 1) / 2) & 1)
        at = minus(0, at);
    std::ostringstream out;
    out << std::setprecision(12) << "{\"status\":\"" << status << "\",\"reason\":\"" << reason
        << "\",\"shape_bits\":5,\"n\":" << n << ",\"prime\":" << P
        << ",\"formulation\":\"even_jackson_restricted_J\",\"coefficient_mask\":\"J-I\",\"trace_kind\":\"J\","
           "\"kernel_exponent\":"
        << n << ",\"coefficient_exponent\":" << coefficient_exponent << ",\"geometry\":[" << n / 2 << ","
        << n / 2 << "],\"contributing_types\":" << contributing_types << ",\"endpoints_with_helpers\":" << nt
        << ",\"orbits_planned\":" << jobs.size() << ",\"scope\":\"" << (component ? "component" : "whole")
        << "\",\"aligned\":" << (align_lower ? "true" : "false")
        << ",\"shared_gate_scales\":" << (shared_gate_scales ? "true" : "false")
        << ",\"triangular_forms\":" << (triangular_forms ? "true" : "false")
        << ",\"AT_residue\":" << (complete && !component ? std::to_string(at) : "null")
        << ",\"coefficient_residue\":" << (complete && !component ? std::to_string(coeff) : "null")
        << ",\"blocks\":[";
    bool comma = false;
    for (int i = 0; i < nt; i++)
        if (!details[rep[i]].empty()) {
            if (comma)
                out << ',';
            comma = true;
            out << "{\"nu\":" << types[i].nu << ",\"trace\":" << values[rep[i]]
                << ",\"computed_from\":" << types[rep[i]].nu << '}';
        }
    out << "],\"orbits\":[";
    comma = false;
    for (auto &d : details)
        if (!d.empty()) {
            if (comma)
                out << ',';
            comma = true;
            out << d;
        }
    out << "],\"upper_controls\":[";
    comma = false;
    if (compare_upper)
        for (int i : jobs) {
            if (comma)
                out << ',';
            comma = true;
            out << "{\"nu\":" << types[i].nu << ",\"trace\":" << controls[i]
                << ",\"product_nonzeros\":" << control_nonzero[i] << '}';
        }
    out << "],\"upper_control_enabled\":" << (compare_upper ? "true" : "false")
        << ",\"upper_control_seconds\":" << control_s
        << ",\"target_component_probe\":" << (component ? "true" : "false") << ",\"seconds\":" << elapsed()
        << ",\"basis_seconds\":" << basis_s << ",\"row_seconds\":" << rows_s
        << ",\"preparation_seconds\":" << prep_s
        << ",\"end_seconds\":" << elapsed() - basis_s - rows_s - prep_s
        << ",\"peak_rss_bytes\":" << rss_peak()
        << ",\"stream_top_rows_requested\":" << (stream_top_rows ? "true" : "false")
        << ",\"stream_top_rows_applied\":" << (stream_top_rows && !compare_upper ? "true" : "false")
        << ",\"streamed_local_entries\":" << streamed_local_entries
        << ",\"local_mix_mode\":" << local_mix_mode << ",\"local_group_mode\":" << local_group_mode
        << ",\"local_group_comparisons\":" << local_group_comparisons
        << ",\"local_group_compared_entries\":" << local_group_compared_entries
        << ",\"local_mix_comparisons\":" << local_mix_comparisons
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
        << ",\"principal_panel_size\":" << principal_panel_size
        << ",\"principal_comparisons\":" << principal_comparisons
        << ",\"projector_queries\":" << projector_queries << ",\"projector_dot_terms\":" << projector_terms
        << ",\"square_forms\":" << square_forms << ",\"square_form_comparisons\":" << square_form_comparisons
        << ",\"square_form_entries\":" << square_form_entries
        << ",\"square_gram_calls\":" << square_gram_calls << ",\"square_gram_terms\":" << square_gram_terms
        << ",\"square_gram_blas_calls\":" << square_gram_blas_calls
        << ",\"square_gram_limb_products\":" << square_gram_limb_products
        << ",\"form_dense_terms\":" << form_terms << ",\"alignment_dense_terms\":" << alignment_terms
        << ",\"aligned_pairs\":" << alignment_pairs << ",\"hodge_row_preparation_terms\":" << hodge_terms
        << ",\"upper_basis_absent_in_selected_phase\":true,\"target_runs_enabled\":false,\"threads\":"
        << threads << ",\"rss_threshold_bytes\":" << rss_limit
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
        << "}\n";
    std::string report = out.str();
    std::ostringstream sparse;
    sparse << ",\"sparse_gram_mode\":" << sparse_gram_mode
           << ",\"sparse_threshold\":" << sparse_gram_threshold << ",\"sparse_groups\":" << sparse_groups
           << ",\"sparse_selected\":" << sparse_selected << ",\"sparse_full_terms\":" << sparse_full_terms
           << ",\"sparse_live_full_terms\":" << sparse_live_full_terms
           << ",\"sparse_triangle_terms\":" << sparse_triangle_terms
           << ",\"sparse_actual_terms\":" << sparse_actual_terms << ",\"sparse_products\":" << sparse_products
           << ",\"sparse_zero_owner_pairs\":" << sparse_zero_owner_pairs
           << ",\"sparse_owner_pairs\":" << sparse_owner_pairs
           << ",\"sparse_comparisons\":" << sparse_comparisons
           << ",\"sparse_compared_entries\":" << sparse_compared_entries;
    sparse << ",\"tiled_gram_panel\":" << tiled_gram_panel << ",\"tiled_gram_calls\":" << tiled_gram_calls
           << ",\"tiled_gram_peak_double_entries\":" << tiled_gram_peak_double_entries;
    sparse << ",\"lean_end\":" << (lean_end ? "true" : "false") << ",\"end_panel\":" << end_panel
           << ",\"end_panel_calls\":" << end_panel_calls << ",\"end_fallback_calls\":" << end_fallback_calls
           << ",\"end_double_peak_entries\":" << end_double_peak
           << ",\"end_released_entries\":" << end_released_entries;
    sparse << ",\"retired_pairing_entries\":" << retired_pairing_entries << ",\"numerical_snapshots\":[";
    for (size_t i = 0; i < memory_snapshots.size(); i++) {
        if (i)
            sparse << ',';
        sparse << memory_snapshots[i];
    }
    sparse << ']';
    sparse << ",\"end_workspace_limit\":" << end_workspace_limit
           << ",\"end_reserved_peak\":" << end_reserved_peak
           << ",\"end_largest_weight\":" << end_largest_weight;
    sparse << ",\"packed_reads_requested\":" << packed_reads_requested
           << ",\"packed_reads_applied\":" << (packed_reads_ready ? "true" : "false")
           << ",\"row_gather_mode\":" << row_gather_mode << ",\"packed_entries\":" << packing_entries
           << ",\"packing_released_capacity\":" << packing_released_capacity
           << ",\"packing_extra_peak_bytes\":" << packing_extra_peak
           << ",\"packing_seconds\":" << packing_seconds;
    sparse << ",\"stream_hodge_requested\":" << stream_hodge_requested
           << ",\"stream_hodge_applied\":" << (stream_hodge_applied ? "true" : "false")
           << ",\"stream_hodge_fallback\":\"" << stream_hodge_fallback
           << "\",\"stream_shared_count\":" << stream_shared_count
           << ",\"stream_hodge_count\":" << stream_hodge_count
           << ",\"stream_identity_terms_avoided\":" << stream_identity_terms_avoided
           << ",\"stream_reverse_terms_avoided\":" << stream_reverse_terms_avoided
           << ",\"stream_hodge_entries\":" << stream_hodge_entries
           << ",\"stream_hodge_setup_seconds\":" << stream_hodge_setup_seconds
           << ",\"stream_finalize_seconds\":" << stream_finalize_seconds
           << ",\"stream_basis_pack_seconds\":" << stream_basis_pack_seconds
           << ",\"stream_pairing_entries_released\":" << stream_pairing_entries_released
           << ",\"stream_pack_worker_seconds\":" << double(stream_pack_ns) / 1e9
           << ",\"stream_postprocess_worker_seconds\":" << double(stream_postprocess_ns) / 1e9;
    sparse << ",\"dense_gate_mix\":" << (dense_gate_mix ? "true" : "false")
           << ",\"gate_dense_terms\":" << gate_dense_terms
           << ",\"whole_mix_comparisons\":" << whole_mix_comparisons
           << ",\"whole_mix_entries\":" << whole_mix_entries;
    pivot_whole_output(sparse);
    end_gate_output(sparse);
    gram_gate_output(sparse);
    coarse_cache_output(sparse);
    live_batch_output(sparse);
    accum_output(sparse);
    congruence_output(sparse);
    global_output(sparse);
    profile_output(sparse);
    input_minor_output(sparse);
    triangular_output(sparse);
    basis_panel_output(sparse);
    wide_close_output(sparse);
    pair_close_output(sparse);
    close_inverse_output(sparse);
    stream_wino_output(sparse);
    direct_product_output(sparse);
    compact_output(sparse);
    factor_spool_output(sparse);
    spool_windows_output(sparse);
    bc_output(sparse);
    pc_output(sparse);
    field_prepare_output(sparse);
    target_minor_output(sparse);
    minor_scale_output(sparse);
    wide_principal_output(sparse);
    demand_top_output(sparse);
    demand_closure_output(sparse);
    demand_pack_output(sparse);
    lazy_basis_output(sparse);
    consume_inputs_output(sparse);
    window_consume_output(sparse);
    resident_output(sparse);
    select_inverse_output(sparse);
    report.insert(report.rfind('}'), sparse.str());
    atomic_text(argv[2], report);
    std::cout << status << " n " << n << " orbits " << type_done << "/" << jobs.size() << " seconds "
              << elapsed() << " reason " << reason << std::endl;
    return (complete || status == "prepared") ? 0 : 3;
}
