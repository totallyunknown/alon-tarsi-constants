// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Packed closing inputs retired after unpacking.
// Tiled exact symmetric updates.
// LDL-only selection and phase-specific work reservations.
// Separate receiver workspace.
// Budgeted lower-type windows.
// Exact global-z traversal. Budgeted windows of immutable parent tables; each
// receiver owns its packed symmetric form. No archived pivot input.
#include "pool.hpp"
#include "axpy16_packed.hpp"
static bool global_enabled = false;
static int global_window_limit = 0;
static double global_retire_seconds = 0, global_metadata_free_seconds = 0, global_table_release_seconds = 0;
static std::vector<std::string> global_window_reports;
static W global_budget = 0, global_table_limit = 0, global_retained = 0, global_reserved_peak = 0,
         global_table_peak = 0, global_metadata_bytes = 0;
static W global_selected = 0, global_finished = 0, global_z_count = 0, global_pair_count = 0,
         global_packing_checks = 0, global_packing_entries = 0;
static W global_released_lower_bytes = 0;
static double global_selection_seconds = 0, global_planning_seconds = 0, global_products_seconds = 0,
              global_distribution_seconds = 0, global_verification_seconds = 0, global_closing_seconds = 0;
static void global_config() {
    if (const char *s = std::getenv("AT_JACKSON_GLOBAL_Z")) {
        std::string v = s;
        if (v != "0" && v != "1")
            throw std::runtime_error("global flag");
        global_enabled = v == "1";
    }
    if (!global_enabled)
        return;
    global_budget = std::getenv("AT_JACKSON_GLOBAL_BYTES")
                        ? std::stoull(std::getenv("AT_JACKSON_GLOBAL_BYTES"))
                        : 4000000000ULL;
    global_table_limit = std::getenv("AT_JACKSON_GLOBAL_TABLE_BYTES")
                             ? std::stoull(std::getenv("AT_JACKSON_GLOBAL_TABLE_BYTES"))
                             : 1000000000ULL;
    if (const char *w = std::getenv("AT_JACKSON_GLOBAL_WINDOW_TYPES"))
        global_window_limit = std::stoi(w);
    if (global_window_limit < 0 || global_window_limit > 65536)
        throw std::runtime_error("global window type limit");
    if (!global_budget || !global_table_limit || !live_batch_enabled || align_lower || accum_oriented ||
        !congruence_enabled || !lean_end || dump_forms || P > 65535 || !gram_end_gate)
        throw std::runtime_error("global packed configuration");
}
#include "factor_spool.hpp"
struct GlobalPick {
    PrincipalSelection meta;
    std::vector<uint16_t> lower, di;
    W bytes() const { return 2 * (lower.capacity() + di.capacity()) + 4 * meta.selected.capacity(); }
    PrincipalSelection unpack() const {
        PrincipalSelection p = meta;
        int q = p.selected.size();
        p.triangle = Matrix(q, q);
        p.diagonal.resize(q);
        p.inverse.resize(q);
        for (int i = 0; i < q; i++) {
            p.triangle.v[W(i) * q + i] = 1;
            p.diagonal[i] = di[i];
            p.inverse[i] = di[q + i];
            for (int j = 0; j < i; j++)
                p.triangle.v[W(i) * q + j] = lower[W(i) * (i - 1) / 2 + j];
        }
        return p;
    }
    static GlobalPick pack(PrincipalSelection p) {
        GlobalPick x;
        int q = p.selected.size();
        x.lower.resize(W(q) * (q - 1) / 2);
        x.di.resize(2 * q);
        for (int i = 0; i < q; i++) {
            x.di[i] = p.diagonal[i];
            x.di[q + i] = p.inverse[i];
            for (int j = 0; j < i; j++)
                x.lower[W(i) * (i - 1) / 2 + j] = p.triangle.v[W(i) * q + j];
        }
        x.meta.selected = std::vector<int>(p.selected.begin(), p.selected.end());
        x.meta.queries = p.queries;
        x.meta.terms = p.terms;
        x.meta.candidates = p.candidates;
        x.meta.passes = p.passes;
        if (x.bytes() != W(q) * q + 7 * W(q))
            throw std::runtime_error("global packed selection capacity");
        if (verify_coarse_cache) {
            auto check = x.unpack();
            if (check.triangle.v != p.triangle.v || check.diagonal != p.diagonal ||
                check.inverse != p.inverse || check.selected != p.selected)
                throw std::runtime_error("global selection roundtrip");
        }
        return x;
    }
};
static std::vector<GlobalPick> compact_saved_picks;
static std::vector<double> compact_saved_seconds;
static bool compact_saved_available = false;
struct GlobalSide {
    int node = -1, original = -1, q = 0;
    std::vector<SelectedLocation> locs;
    std::vector<uint16_t> form;
    Matrix unpack() const {
        Matrix M(q, q);
        for (int i = 0; i < q; i++)
            for (int j = 0; j <= i; j++)
                M.v[W(i) * q + j] = M.v[W(j) * q + i] = form[W(i) * (i + 1) / 2 + j];
        return M;
    }
};
static void global_accumulate(GlobalSide &side, const CoarseGroup &cache, const std::vector<int> &group,
                              const Matrix &C) {
    const auto &locs = side.locs;
    int count = cache.tokens.size();
    std::vector<int> slots(locs.size(), -1);
    for (int i : group) {
        const auto &x = locs[i];
        slots[i] = cache.index.at(x.original < 0 ? x.rid : -1 - x.original);
    }
    W reads = 0, runs = 0, run_entries = 0, vector_entries = 0, irregular = 0;
    for (size_t ia = 0; ia < group.size(); ia++) {
        check();
        int a = group[ia], sa = slots[a];
        const auto &A = locs[a];
        for (size_t ib = 0; ib <= ia; ib++) {
            int b = group[ib], sb = slots[b];
            const auto &B = locs[b];
            U factor = mul(C.v[W(a) * C.c + b], mul(A.scalar, B.scalar));
            if (!factor)
                continue;
            W offset = cache.offsets[W(sa) * count + sb];
            if (offset == UINT64_MAX)
                continue;  // Exact zero factor, removed during table construction.
            bool tr = sa > sb;
            int cols = cache.dims[tr ? sa : sb];
            at_axpy16_packed::Scale scale(P, factor);
            for (int i = 0; i < int(A.selected.size()); i++) {
                auto x = A.selected[i];
                int last = ia == ib ? i + 1 : int(B.selected.size());
                if (accum_mode) {
                    for (auto run : B.runs) {
                        if (run.start >= last)
                            break;
                        int len = std::min(run.count, last - run.start);
                        auto y = B.selected[run.start];
                        if (!tr && y.first + len - 1 <= x.first) {
                            vector_entries +=
                                scale.add(side.form.data() + W(x.first) * (x.first + 1) / 2 + y.first,
                                          cache.narrow.data() + offset + W(x.second) * cols + y.second, len,
                                          accum_mode == 2);
                            runs++;
                            run_entries += len;
                            reads += len;
                        } else
                            for (int j = run.start; j < run.start + len; j++) {
                                auto y = B.selected[j];
                                W at = offset +
                                       (tr ? W(y.second) * cols + x.second : W(x.second) * cols + y.second);
                                int u = x.first, v = y.first;
                                if (u < v)
                                    std::swap(u, v);
                                W to = W(u) * (u + 1) / 2 + v;
                                side.form[to] = scale.scalar(cache.narrow[at], side.form[to]);
                                reads++;
                                irregular++;
                            }
                    }
                } else
                    for (int j = 0; j < last; j++) {
                        auto y = B.selected[j];
                        W at = offset + (tr ? W(y.second) * cols + x.second : W(x.second) * cols + y.second);
                        int u = x.first, v = y.first;
                        if (u < v)
                            std::swap(u, v);
                        W to = W(u) * (u + 1) / 2 + v;
                        side.form[to] = plus(side.form[to], mul(factor, cache.narrow[at]));
                        reads++;
                    }
            }
        }
    }
    coarse_reads += reads;
    accum_runs += runs;
    accum_run_entries += run_entries;
    accum_vector_entries += vector_entries;
    accum_irregular_entries += irregular;
}
struct GlobalRequest {
    int sid;
    size_t begin, end;
    W workspace = 0;
};
template <class T> static void global_retire_vector(std::vector<T> &v) {
    global_released_lower_bytes += sizeof(T) * v.capacity();
    std::vector<T>().swap(v);
}
static void global_retire_lower() {
    for (auto &n : nodes) {
        global_retire_vector(n.X);
        global_retire_vector(n.norms);
        global_retire_vector(n.inorms);
        global_retire_vector(n.ambient_norms);
    }
    for (auto &r : rows)
        for (auto &b : r.blocks)
            global_retire_vector(b.A);
    for (auto &w : whole_jobs) {
        global_retire_vector(w.value.v);
        global_retire_vector(w.form.rows.v);
        global_retire_vector(w.form.diagonal);
    }
    for (auto &c : compose_jobs) {
        global_retire_vector(c.value.v);
        global_retire_vector(c.shared.v);
    }
    for (auto &x : packed_bases)
        global_retire_vector(x);
    for (auto &x : packed_shared)
        global_retire_vector(x);
    for (auto &x : packed_hodge)
        global_retire_vector(x.second);
    for (auto &x : hodge_shared)
        global_retire_vector(x.second.v);
    for (auto &x : selections)
        global_retire_vector(x.second.E.v);
    packed_basis_bytes = packed_shared_bytes = packed_hodge_bytes = 0;
    global_lower_retired = true;
}
static W global_row_weight(const CoarseGroup &c, int r, int a) {
    W work = 0;
    for (int start = 0; start < int(c.right[a].size());) {
        int width;
        int end = coarse_chunk_end(c, a, r, start, width);
        work = std::max<W>(work,
                           12 * W(r) * c.dims[a] + 12 * W(r) * width + 12 * W(c.dims[a]) * width + 8388608);
        start = end;
    }
    return work;
}
static void global_build_row_original(CoarseGroup &c, const std::vector<U> &diagonal, int a) {
    check();
    int r = diagonal.size(), count = c.tokens.size();
    auto av = coarse_view(c.tokens[a], c.zid);
    Matrix A(r, av.c);
    for (W k = 0; k < A.v.size(); k++)
        A.v[k] = av[k];
    for (int start = 0; start < int(c.right[a].size());) {
        int width;
        int end = coarse_chunk_end(c, a, r, start, width);
        Matrix B(r, width);
        int off = 0;
        for (int k = start; k < end; k++) {
            auto bv = coarse_view(c.tokens[c.right[a][k]], c.zid);
            for (int row = 0; row < r; row++)
                for (int col = 0; col < bv.c; col++)
                    B.v[W(row) * width + off + col] = mul(diagonal[row], bv[W(row) * bv.c + col]);
            off += bv.c;
        }
        auto product = dense(A.v.data(), B.v.data(), A.c, width, r, true);
        coarse_products++;
        coarse_product_terms += W(A.c) * width * r;
        off = 0;
        for (int k = start; k < end; k++) {
            int b = c.right[a][k], w = c.dims[b];
            W to = c.offsets[W(a) * count + b];
            for (int row = 0; row < A.c; row++)
                for (int col = 0; col < w; col++)
                    c.narrow[to + W(row) * w + col] = product[W(row) * width + off + col];
            off += w;
        }
        start = end;
    }
}
#include "direct_hook.hpp"
#include "receiver_gram.hpp"
#include "resident_window.hpp"
#include "resident_windows.hpp"
#include "consume.hpp"
#include "select_phase.hpp"
static void global_selected_jobs(const std::vector<int> &jobs, const std::vector<EndType> &types, int threads,
                                 std::vector<std::string> &details,
                                 const std::function<void(int, U)> &finish) {
    receiver_config();
    phase_work_config();
    consume_end_config();
    if (consume_end_enabled && !phase_work_enabled)
        throw std::runtime_error("consume end configuration");
    resident_relief("before_forms");
    double begin = elapsed();
    ATGlobalPool pool(threads);
    std::vector<GlobalPick> picks(types.size());
    std::vector<GlobalSide> sides(2 * types.size());
    std::vector<double> selection_seconds(types.size());
    std::vector<uint64_t> weights(types.size()), selection_weights(types.size()),
        closing_weights(types.size());
    W retained_bound = 0, pick_bound = 0, maxwork = 0, maxselect = 0, maxclose = 0;
    for (int i : jobs) {
        W q = nodes[types[i].left].q;
        retained_bound += 3 * q * q + 9 * q;
        pick_bound += q * q + 7 * q;
        weights[i] = end_matrix_weight(types[i]) + (verify_coarse_cache ? 8 * q * q : 0);
        maxwork = std::max<W>(maxwork, weights[i]);
        selection_weights[i] = phase_work_enabled ? phase_selection_weight(types[i]) : weights[i];
        closing_weights[i] = phase_work_enabled ? phase_closing_weight(types[i]) : weights[i];
        maxselect = std::max<W>(maxselect, selection_weights[i]);
        maxclose = std::max<W>(maxclose, closing_weights[i]);
    }
    phase_selection_retained = phase_work_enabled ? pick_bound : retained_bound;
    phase_selection_max = maxselect;
    phase_closing_max = maxclose;
    phase_old_max = maxwork;
    if (phase_selection_retained >= global_budget || maxselect > global_budget - phase_selection_retained)
        throw std::runtime_error("global selection arrays admission");
    // Check the later phase too, before performing any selection. It reserves
    // both forms and the closing/optional verification jobs, but not yet now.
    if (retained_bound >= global_budget || maxclose > global_budget - retained_bound ||
        (verify_coarse_cache && maxwork > global_budget - retained_bound))
        throw std::runtime_error("global retained arrays admission");
    auto selected = pool.run(jobs, selection_weights, global_budget - phase_selection_retained, [&](int i) {
        reset_work();
        double start = elapsed();
        if (!compact_saved_available ||
            compact_saved_picks[i].meta.selected.size() != size_t(nodes[types[i].left].q))
            throw std::runtime_error("missing early pivot selection");
        picks[i] = std::move(compact_saved_picks[i]);
        selection_seconds[i] = compact_saved_seconds[i];
        reset_work();
    });
    compact_saved_available = false;
    compact_pick_bytes = 0;
    global_selected = selected.completed;
    phase_selection_peak = phase_selection_retained + selected.peak_reserved;
    global_reserved_peak = phase_selection_peak;
    global_selection_seconds = elapsed() - begin;
    W actual_picks = 0;
    for (int i : jobs)
        actual_picks += picks[i].bytes();
    if (actual_picks != pick_bound)
        throw std::runtime_error("selection retained capacity");
    if (retained_bound >= global_budget || maxclose > global_budget - retained_bound)
        throw std::runtime_error("global phase transition admission");
    global_reserved_peak = std::max(global_reserved_peak, retained_bound);
    if (verify_coarse_cache) {
        global_packing_checks = jobs.size();
        for (int i : jobs) {
            W q = nodes[types[i].left].q;
            global_packing_entries += q * q + 3 * q;
        }
    }
    double startplan = elapsed();
    std::vector<std::vector<std::pair<int, int>>> byz(nodes.size());
    global_metadata_bytes = sizeof(GlobalPick) * picks.capacity() + sizeof(GlobalSide) * sides.capacity() +
                            sizeof(byz[0]) * byz.capacity();
    for (int i : jobs) {
        global_retained += picks[i].bytes();
        for (int side = 0; side < 2; side++) {
            int sid = 2 * i + side;
            auto &s = sides[sid];
            s.node = side ? types[i].dl : types[i].left;
            s.original = side ? types[i].left : -1;
            s.q = picks[i].meta.selected.size();
            s.locs = selected_locations(s.node, picks[i].meta.selected, s.original);
            s.form.resize(W(s.q) * (s.q + 1) / 2);
            if (s.form.size() != s.form.capacity())
                throw std::runtime_error("global packed form capacity");
            global_retained += 2 * s.form.capacity();
            global_metadata_bytes += sizeof(SelectedLocation) * s.locs.capacity();
            for (int a = 0; a < int(s.locs.size()); a++) {
                const auto &loc = s.locs[a];
                global_metadata_bytes += sizeof(loc.selected[0]) * loc.selected.capacity() +
                                         sizeof(SelectedRun) * loc.runs.capacity();
                for (const auto &b : rows[loc.rid].blocks)
                    byz[b.target].push_back({sid, a});
            }
        }
    }
    if (global_retained != retained_bound)
        throw std::runtime_error("global packed retained bound");
    for (auto &v : byz) {
        std::sort(v.begin(), v.end());
        global_metadata_bytes += sizeof(v[0]) * v.capacity();
    }
    global_planning_seconds = elapsed() - startplan;
    window_consume_begin();
    resident_inventory_begin();
    resident_relief("before_windows");
    global_windows(pool, byz, sides, weights, maxwork);
    coarse_prepare_seconds += global_products_seconds;
    if (verify_coarse_cache) {
        double vstart = elapsed();
        auto verified = pool.run(jobs, weights, global_budget - global_retained, [&](int i) {
            reset_work();
            Matrix K = sides[2 * i].unpack(), J = sides[2 * i + 1].unpack();
            auto oldK = selected_form_impl(types[i].left, picks[i].meta.selected, -1, false, false),
                 oldJ = selected_form_impl(types[i].dl, picks[i].meta.selected, types[i].left, false, false);
            if (K.v != oldK.v || J.v != oldJ.v)
                throw std::runtime_error("global versus full selected forms");
            coarse_checks += 2;
            coarse_checked_entries += K.v.size() + J.v.size();
            reset_work();
        });
        global_verification_seconds = elapsed() - vstart;
        global_reserved_peak = std::max<W>(global_reserved_peak, global_retained + verified.peak_reserved);
    }
    numerical_snapshot("global_forms_complete");
    double retired_at = elapsed();
    global_retire_lower();
    global_retire_seconds = elapsed() - retired_at;
    numerical_snapshot("global_lower_retired");
    double metadata_at = elapsed();
    std::vector<std::vector<std::pair<int, int>>>().swap(byz);
    for (auto &s : sides)
        std::vector<SelectedLocation>().swap(s.locs);
    global_metadata_free_seconds = elapsed() - metadata_at;
    resident_relief("before_closing");
    double finalstart = elapsed();
    auto closed = pool.run(jobs, closing_weights, global_budget - global_retained, [&](int i) {
        reset_work();
        check();
        Matrix K, J;
        PrincipalSelection pick;
        if (consume_end_enabled)
            pick = consume_end_unpack(picks[i], sides[2 * i], sides[2 * i + 1], K, J, closing_weights[i]);
        else {
            K = sides[2 * i].unpack();
            J = sides[2 * i + 1].unpack();
            pick = picks[i].unpack();
        }
        U value = selected_trace_ready(types[i], details[i], std::move(pick), selection_seconds[i], &K, &J);
        finish(i, value);
        reset_work();
    });
    global_finished = closed.completed;
    global_closing_seconds = elapsed() - finalstart;
    phase_closing_peak = global_retained + closed.peak_reserved;
    global_reserved_peak = std::max<W>(global_reserved_peak, phase_closing_peak);
    for (int i : jobs)
        consume_end_remaining +=
            picks[i].bytes() + 2 * (sides[2 * i].form.capacity() + sides[2 * i + 1].form.capacity());
    if (consume_end_enabled && (consume_end_calls != jobs.size() || consume_end_remaining ||
                                consume_end_released != global_retained))
        throw std::runtime_error("consume end global coverage");
    if (!consume_end_enabled && consume_end_remaining != global_retained)
        throw std::runtime_error("unconsumed end coverage");
    if (global_selected != jobs.size() || global_finished != jobs.size() ||
        global_reserved_peak > global_budget)
        throw std::runtime_error("global count or reservation invariant");
}
static void global_output(std::ostream &out) {
    global_windows_output(out);
    receiver_output(out);
    phase_work_output(out);
    consume_end_output(out);
    out << ",\"global_enabled\":" << (global_enabled ? "true" : "false")
        << ",\"global_budget\":" << global_budget << ",\"global_table_limit\":" << global_table_limit
        << ",\"global_retained_bytes\":" << global_retained
        << ",\"global_reserved_peak\":" << global_reserved_peak
        << ",\"global_table_peak\":" << global_table_peak
        << ",\"global_metadata_bytes\":" << global_metadata_bytes
        << ",\"global_selected\":" << global_selected << ",\"global_finished\":" << global_finished
        << ",\"global_z_count\":" << global_z_count << ",\"global_pair_count\":" << global_pair_count
        << ",\"global_packing_checks\":" << global_packing_checks
        << ",\"global_packing_entries\":" << global_packing_entries
        << ",\"global_lower_retired\":" << (global_lower_retired ? "true" : "false")
        << ",\"global_released_lower_bytes\":" << global_released_lower_bytes
        << ",\"global_selection_seconds\":" << global_selection_seconds
        << ",\"global_planning_seconds\":" << global_planning_seconds
        << ",\"global_products_seconds\":" << global_products_seconds
        << ",\"global_distribution_seconds\":" << global_distribution_seconds
        << ",\"global_verification_seconds\":" << global_verification_seconds
        << ",\"global_closing_seconds\":" << global_closing_seconds;
}
