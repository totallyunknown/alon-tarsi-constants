// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Inverse diagonal blocks reused throughout paired closing.
// Paired right-hand sides for the two congruences.
// Whole trailing-row updates in congruence solves.
// Small basis panel with canonical-prefix validation.
// Cached exact diagonal-block pivot solves.
// Ordinary whole operators from both selected coordinate sets.
// Packed closing inputs retired after unpacking.
// Tiled exact symmetric updates.
// LDL-only selection and phase-specific work reservations.
// Separate receiver workspace.
// Budgeted lower-type windows.
// Global z loop with packed end storage.
// Exact unit-lower congruence closing.
// Contiguous exact modular distribution.
// Bounded online batches, single pivot selection, immutable shared products.
// Bounded multi-type reuse experiment: at most eight AT16 orbits.
// Precomputed, immutable coarse lower cross products.
// Selected end gates from upward ladders and a weighted Gram product.
// Direct output-parent lookup when assembling selected end gates.
// Jackson driver with pivot-restricted lower whole operators.
// Enable the existing exact dense whole-operator gate mix.
// Diagnostic job timings; not the benchmark binary.
// Stream Hodge-adjusted packed factors in their preparation workers.
// Read-only residue packing and row-wise fused gather.
// Release dead selected forms and consume the last product by panels.
// Selective Gram rectangles, Jackson restriction, explicit mask/exponent/normalization.
// Ordinary J operators and complementary helper endpoints; no signed basis.
// Private field-width-preserving backend; independent upper-basis control.
//
// The machinery of the even (Jackson) kernel: principal selections of the upper bases, Hodge preparation,
// selected end forms and gates, congruence closing, the global packed end and the upper-basis control.
// Included by main.cpp after the tower backend.
#include <set>
#include "basis_cache.hpp"
#include "lazy_basis.hpp"
#include "square_gram.hpp"
#include <cstdlib>
// Keep the baseline reproducible; request the checked lifetime change explicitly.
static bool stream_top_rows = std::getenv("AT_JACKSON_STREAM_TOP_ROWS") != nullptr;
static std::atomic<W> streamed_local_entries{0};
// Exact alternate path; no AT14 wall-time gain yet, so opt in explicitly.
static bool square_forms = false, verify_square_forms = false;
static SquareClasses square_classes;
static std::map<int, SquareWeights> square_weights;
static std::atomic<W> square_form_comparisons{0}, square_form_entries{0};

static std::map<int, Matrix> lower_hodge;
static std::map<std::pair<int, int>, Matrix> hodge_shared;
static std::map<int, U> hodge_scalar, upper_scale;
static W alignment_terms = 0, hodge_terms = 0, alignment_pairs = 0;
static std::atomic<W> form_terms{0}, projector_queries{0}, projector_terms{0};
static bool dump_forms = false, align_lower = true;
static bool triangular_forms = false, shared_gate_scales = true;
static std::map<std::pair<int, int>, U> common_gate_scales;
static thread_local double selected_gate_seconds = 0, selected_bilinear_seconds = 0,
                           selected_gather_seconds = 0;
static bool shape_less(Shape a, Shape b) {
    for (int i = 0; i < 8; i++)
        if (part(a, i) != part(b, i))
            return part(a, i) < part(b, i);
    return false;
}
static Matrix eye(int n) {
    Matrix I(n, n);
    for (int i = 0; i < n; i++)
        I.v[W(i) * n + i] = 1;
    return I;
}
static void symmetric_check(const Matrix &A) {
    if (A.r != A.c)
        throw std::runtime_error("square form shape");
    static const bool blocked =
        std::getenv("AT_JACKSON_SPARSE_GRAM") && std::string(std::getenv("AT_JACKSON_SPARSE_GRAM")) == "4";
    if (blocked) {
        for (int a = 0; a < A.r; a += 64)
            for (int b = 0; b <= a; b += 64)
                for (int i = a; i < std::min(a + 64, A.r); i++)
                    for (int j = b; j < std::min(b + 64, A.r) && j < i; j++)
                        if (A.v[W(i) * A.c + j] != A.v[W(j) * A.c + i])
                            throw std::runtime_error("selected form symmetry");
    } else
        for (int i = 0; i < A.r; i++)
            for (int j = 0; j < i; j++)
                if (A.v[W(i) * A.c + j] != A.v[W(j) * A.c + i])
                    throw std::runtime_error("selected form symmetry");
}

static bool consume_input_phase = false;
static std::vector<uint8_t> consumed_end_targets;
#include "window_readonly.hpp"
struct PrincipalSelection {
    std::vector<int> selected;
    Matrix gram, triangle;
    std::vector<U> diagonal, inverse;
    W queries = 0, terms = 0, candidates = 0;
    int passes = 0;
    // Callback makes the production selector available to independent isotropic tests.
    void choose(int D, int q, const std::function<U(int, int)> &entry) {
        if (q >= int(P))
            throw std::runtime_error("principal selection needs rank < prime");
        gram = Matrix(q, q);
        triangle = Matrix(q, q);
        std::vector<bool> used(D, false);
        while (int(selected.size()) < q) {
            int before = selected.size();
            passes++;
            for (int i = 0; i < D && int(selected.size()) < q; i++) {
                check();
                if (used[i])
                    continue;
                candidates++;
                int r = selected.size();
                std::vector<U> row(r), ell(r);
                for (int j = 0; j < r; j++)
                    row[j] = entry(i, selected[j]);
                U diag = entry(i, i);
                for (int j = 0; j < r; j++) {
                    U x = row[j];
                    for (int k = 0; k < j; k++)
                        x = minus(x, mul(mul(ell[k], diagonal[k]), triangle.v[W(j) * q + k]));
                    ell[j] = mul(x, inverse[j]);
                }
                U residual = diag;
                for (int k = 0; k < r; k++)
                    residual = minus(residual, mul(mul(ell[k], ell[k]), diagonal[k]));
                if (!residual)
                    continue;
                for (int j = 0; j < r; j++) {
                    gram.v[W(r) * q + j] = gram.v[W(j) * q + r] = row[j];
                    triangle.v[W(r) * q + j] = ell[j];
                }
                gram.v[W(r) * q + r] = diag;
                triangle.v[W(r) * q + r] = 1;
                diagonal.push_back(residual);
                inverse.push_back(inv(residual));
                selected.push_back(i);
                used[i] = true;
            }
            if (int(selected.size()) == before)
                throw std::runtime_error("no principal pivot despite rank < prime");
        }
    }
};
#include "cached_selection.hpp"
static int principal_panel_size = 0;
static bool verify_principal_panels = false;
static std::atomic<W> principal_comparisons{0};
static PrincipalSelection select_principal_scalar(int id) {
    const Node &s = nodes[id];
    std::vector<std::pair<int, int>> addresses;
    for (int b = 0; b < int(s.branches.size()); b++)
        for (int i = 0; i < nodes[s.branches[b].id].q; i++)
            addresses.emplace_back(b, i);
    PrincipalSelection result;
    U ig = inv(s.g), mult = mul(s.g - 1, ig);
    auto entry = [&](int i, int j) {
        result.queries++;
        auto [bi, a] = addresses[i];
        auto [bj, b] = addresses[j];
        auto tb = s.branches[bi];
        auto sb = s.branches[bj];
        lazy_basis_branch(id, bi);
        lazy_basis_branch(id, bj);
        Node &target = nodes[tb.id];
        Node &source = nodes[sb.id];
        U value = i == j ? mul(s.ambient_norms[i], ig) : 0;
        if (s.g == 1)
            return value;
        for (auto sg : grandchildren(source, s.d)) {
            Node &h = get(sg.id);
            Branch dummy;
            const Branch *tg = find_grand(target, h.nu, s.d, dummy);
            if (!tg)
                continue;
            U dot = 1;
            if (s.d > 2) {
                dot = 0;
                for (int k = 0; k < h.q; k++)
                    dot = plus(
                        dot,
                        mul(h.norms[k],
                            mul(end_basis_view(int(&target - nodes.data()))[W(tg->off + k) * target.q + a],
                                end_basis_view(int(&source - nodes.data()))[W(sg.off + k) * source.q + b])));
                result.terms += h.q;
            }
            U gate = 0;
            for (auto edge : swap_row(s.nu, h.nu, source.nu, s.d, s.content.back()))
                if (edge.first == target.nu) {
                    gate = edge.second;
                    break;
                }
            value = plus(value, mul(mul(tb.factor, mult), mul(mul(tg->factor, gate), dot)));
        }
        return value;
    };
    result.choose(s.D, s.q, entry);
    projector_queries += result.queries;
    projector_terms += result.terms;
    return result;
}

// One projector panel: reuse each scalar GT coefficient for all coordinates
// of a branch pair, and contract the lower coordinates as a matrix product.
static Matrix projector_panel(int id, const std::vector<int> &aa, const std::vector<int> &bb, W &terms) {
    const Node &s = nodes[id];
    Matrix answer(aa.size(), bb.size());
    U ig = inv(s.g), mult = mul(s.g - 1, ig);
    using Pick = std::vector<std::pair<int, int>>;
    std::map<int, Pick> targets, sources;
    auto group = [&](const std::vector<int> &positions, std::map<int, Pick> &result) {
        for (int j = 0; j < int(positions.size()); j++) {
            int pos = positions[j];
            bool found = false;
            for (int bi = 0; bi < int(s.branches.size()); bi++) {
                auto br = s.branches[bi];
                if (pos >= br.off && pos < br.off + nodes[br.id].q) {
                    result[bi].push_back({j, pos - br.off});
                    found = true;
                    break;
                }
            }
            if (!found)
                throw std::runtime_error("projector panel coordinate");
        }
    };
    group(aa, targets);
    group(bb, sources);
    for (const auto &x : targets)
        lazy_basis_branch(id, x.first);
    for (const auto &x : sources)
        lazy_basis_branch(id, x.first);
    for (int i = 0; i < answer.r; i++)
        for (int j = 0; j < answer.c; j++)
            if (aa[i] == bb[j])
                answer.v[W(i) * answer.c + j] = mul(ig, s.ambient_norms[aa[i]]);
    if (s.g == 1)
        return answer;
    for (const auto &source_group : sources) {
        auto sb = s.branches[source_group.first];
        Node &source = nodes[sb.id];
        const auto &sp = source_group.second;
        for (auto sg : grandchildren(source, s.d)) {
            Node &h = get(sg.id);
            Matrix B(h.q, sp.size());
            for (int k = 0; k < h.q; k++)
                for (int j = 0; j < int(sp.size()); j++)
                    B.v[W(k) * B.c + j] =
                        s.d == 2 ? 1
                                 : mul(h.norms[k],
                                       end_basis_view(int(
                                           &source - nodes.data()))[W(sg.off + k) * source.q + sp[j].second]);
            for (auto edge : swap_row(s.nu, h.nu, source.nu, s.d, s.content.back())) {
                auto branch = s.where.find(edge.first);
                if (branch == s.where.end())
                    continue;
                auto selected = targets.find(branch->second);
                if (selected == targets.end())
                    continue;
                auto tb = s.branches[branch->second];
                Node &target = nodes[tb.id];
                Branch dummy;
                const Branch *tg = find_grand(target, h.nu, s.d, dummy);
                if (!tg)
                    continue;
                const auto &tp = selected->second;
                Matrix A(h.q, tp.size());
                for (int k = 0; k < h.q; k++)
                    for (int i = 0; i < int(tp.size()); i++)
                        A.v[W(k) * A.c + i] =
                            s.d == 2 ? 1
                                     : end_basis_view(int(
                                           &target - nodes.data()))[W(tg->off + k) * target.q + tp[i].second];
                auto value = dense(A.v.data(), B.v.data(), A.c, B.c, h.q, true);
                terms += W(A.c) * B.c * h.q;
                U factor = mul(mul(tb.factor, mult), mul(tg->factor, edge.second));
                for (int i = 0; i < A.c; i++)
                    for (int j = 0; j < B.c; j++) {
                        W to = W(tp[i].first) * answer.c + sp[j].first;
                        answer.v[to] = plus(answer.v[to], mul(factor, value[W(i) * B.c + j]));
                    }
            }
        }
    }
    return answer;
}
static PrincipalSelection select_principal(int id, bool keep_gram = true) {
    if (principal_panel_size <= 0) {
        if (!keep_gram)
            throw std::runtime_error("LDL-only selection needs panels");
        return select_principal_scalar(id);
    }
    const Node &s = nodes[id];
    PrincipalSelection result;
    principal_blocked(
        result, s.D, s.q,
        [&](const std::vector<int> &a, const std::vector<int> &b) {
            result.queries += W(a.size()) * b.size();
            return projector_panel(id, a, b, result.terms);
        },
        principal_panel_size, keep_gram);
    projector_queries += result.queries;
    projector_terms += result.terms;
    if (verify_principal_panels) {
        auto old = select_principal_scalar(id);
        if (result.selected != old.selected || result.gram.v != old.gram.v ||
            result.triangle.v != old.triangle.v || result.diagonal != old.diagonal ||
            result.candidates != old.candidates || result.passes != old.passes)
            throw std::runtime_error("blocked versus scalar full principal selection");
        principal_comparisons++;
    }
    return result;
}

// Reuse the LDL factors already constructed by selection. Panel updates use
// the exact modular dense backend; no second Gram factorization is performed.
static Matrix ldl_solve(const PrincipalSelection &s, Matrix B, int panel = 32) {
    int n = s.gram.r, m = B.c;
    if (B.r != n)
        throw std::runtime_error("LDL solve shape");
    const Matrix &L = s.triangle;
    for (int start = 0; start < n; start += panel) {
        check();
        int end = std::min(n, start + panel);
        for (int i = start; i < end; i++)
            for (int k = start; k < i; k++) {
                U x = L.v[W(i) * n + k];
                if (x)
                    for (int j = 0; j < m; j++)
                        B.v[W(i) * m + j] = minus(B.v[W(i) * m + j], mul(x, B.v[W(k) * m + j]));
            }
        for (int row = end; row < n; row += 128) {
            int h = std::min(128, n - row);
            Matrix A(h, end - start);
            for (int i = 0; i < h; i++)
                std::copy_n(L.v.begin() + W(row + i) * n + start, A.c, A.v.begin() + W(i) * A.c);
            auto update = dense(A.v.data(), B.v.data() + W(start) * m, h, m, A.c);
            for (W i = 0; i < update.size(); i++)
                B.v[W(row) * m + i] = minus(B.v[W(row) * m + i], update[i]);
        }
    }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < m; j++)
            B.v[W(i) * m + j] = mul(B.v[W(i) * m + j], s.inverse[i]);
    for (int end = n; end > 0;) {
        check();
        int start = std::max(0, end - panel);
        for (int i = end - 1; i >= start; i--)
            for (int k = i + 1; k < end; k++) {
                U x = L.v[W(k) * n + i];
                if (x)
                    for (int j = 0; j < m; j++)
                        B.v[W(i) * m + j] = minus(B.v[W(i) * m + j], mul(x, B.v[W(k) * m + j]));
            }
        for (int row = 0; row < start; row += 128) {
            int h = std::min(128, start - row);
            Matrix A(h, end - start);
            for (int i = 0; i < h; i++)
                for (int k = start; k < end; k++)
                    A.v[W(i) * A.c + k - start] = L.v[W(k) * n + row + i];
            auto update = dense(A.v.data(), B.v.data() + W(start) * m, h, m, A.c);
            for (W i = 0; i < update.size(); i++)
                B.v[W(row) * m + i] = minus(B.v[W(row) * m + i], update[i]);
        }
        end = start;
    }
    return B;
}
static void prepare_hodge(const std::vector<EndType> &types, int n) {
    std::set<int> family;
    for (auto t : types)
        for (auto b : nodes[t.left].branches)
            family.insert(b.id);
    for (int id : family) {
        int other = node_id(complement(nodes[id].nu, nodes[id].d, n), nodes[id].content);
        if (!family.count(other))
            throw std::runtime_error("incomplete Hodge family");
        lower_hodge[id] = riesz_basis(id, other, eye(nodes[id].q), n);
    }
    for (auto t : types)
        upper_scale[t.left] = similitude_ambient(t.left, t.dl, n);
    // All pairings are obtained before changing any canonical basis.
    if (align_lower)
        for (int id : family) {
            int other = node_id(complement(nodes[id].nu, nodes[id].d, n), nodes[id].content);
            if (!shape_less(nodes[id].nu, nodes[other].nu))
                continue;
            Node &L = nodes[id];
            Node &R = nodes[other];
            const Matrix &Q = lower_hodge.at(id);
            U scale = similitude_basis(id, other, n);
            R.X = dense(R.X.data(), Q.v.data(), R.D, R.q, R.q);
            alignment_terms += W(R.D) * R.q * R.q;
            R.norms.resize(R.q);
            R.inorms.resize(R.q);
            for (int i = 0; i < R.q; i++) {
                R.norms[i] = mul(scale, L.norms[i]);
                R.inorms[i] = inv(R.norms[i]);
            }
            R.pivots.clear();
            int rid = row_ids.at({other, (1 << R.d) - 1});
            for (auto &b : rows[rid].blocks) {
                auto &c = compose_jobs.at(compose_ids.at({rid, b.target, false}));
                if (!c.shared_ready)
                    throw std::runtime_error("missing shared rows before alignment");
                if (c.shared.r)
                    c.shared = multiply(c.shared, Q);
                alignment_terms += W(c.shared.r) * R.q * R.q;
            }
            hodge_scalar[id] = 1;
            hodge_scalar[other] = scale;
            alignment_pairs++;
        }
    if (align_lower) {
        for (auto kv : hodge_scalar)
            lower_hodge.erase(kv.first);
        for (auto &node : nodes)
            if (node.d == n / 2 && !full_basis[&node - nodes.data()]) {
                node.D = 0;
                node.branches.clear();
                node.where.clear();
                node.ambient_norms.clear();
                build_layout(&node - nodes.data());
            }
    }
    for (auto &kv : lower_hodge) {
        int source = kv.first;
        int target = node_id(complement(nodes[source].nu, nodes[source].d, n), nodes[source].content);
        int rid = row_ids.at({target, (1 << nodes[target].d) - 1});
        for (auto &b : rows[rid].blocks) {
            const auto &c = compose_jobs.at(compose_ids.at({rid, b.target, false}));
            Matrix value(c.shared.r, c.shared.c);
            if (value.r)
                value = multiply(c.shared, kv.second);
            hodge_terms += W(value.r) * value.c * value.c;
            hodge_shared[{source, b.target}] = std::move(value);
        }
    }
    pairings_frozen = true;
}
#include "stream_prep.hpp"
struct SelectedRun {
    int start, count;
};
#include "accum.hpp"
struct SelectedLocation {
    int branch, rid, original = -1;
    U scalar = 1, outer_scale = 1, embedding = 1;
    std::vector<std::pair<int, int>> selected;
    std::vector<SelectedRun> runs;
};
#include "compact_columns.hpp"
#include "tiled_gram.hpp"
#include "end_gate.hpp"
#include "gram_gate.hpp"
#include "accum_gram.hpp"
static std::vector<SelectedLocation> selected_locations(int id, const std::vector<int> &pivots,
                                                        int original) {
    const Node &s = nodes[id];
    int q = pivots.size(), d = s.d;
    std::vector<SelectedLocation> locs;
    const Node &from = nodes[original < 0 ? id : original];
    for (auto br : from.branches) {
        SelectedLocation loc;
        for (int j = 0; j < q; j++)
            if (pivots[j] >= br.off && pivots[j] < br.off + nodes[br.id].q)
                loc.selected.emplace_back(j, pivots[j] - br.off);
        if (loc.selected.empty())
            continue;
        if (accum_mode) {
            loc.runs.reserve(loc.selected.size());
            for (int j = 0; j < int(loc.selected.size());) {
                int start = j++;
                while (j < int(loc.selected.size()) &&
                       loc.selected[j].first == loc.selected[j - 1].first + 1 &&
                       loc.selected[j].second == loc.selected[j - 1].second + 1)
                    j++;
                loc.runs.push_back({start, j - start});
            }
        }
        if (original < 0)
            loc.branch = s.where.at(nodes[br.id].nu);
        else {
            const Node &child = nodes[br.id];
            loc.branch = s.where.at(complement(child.nu, child.d, 2 * d));
            auto rb = s.branches[loc.branch];
            U den = 1;
            for (int i = 0; i < child.d; i++)
                for (int j = i + 1; j < child.d; j++)
                    den = mul(den, part(child.nu, i) - i - part(child.nu, j) + j);
            loc.scalar = mul((weight(child.nu) & 1) ? P - 1 : 1, inv(mul(den, rb.factor)));
            auto h = hodge_scalar.find(br.id);
            if (h != hodge_scalar.end())
                loc.scalar = mul(loc.scalar, h->second);
            else
                loc.original = br.id;
        }
        auto target = s.branches[loc.branch];
        loc.rid = row_ids.at({target.id, (1 << (d - 1)) - 1});
        if (shared_gate_scales) {
            loc.outer_scale = mul(target.factor, context_scale(s.nu, nodes[target.id].nu, d, d));
            loc.embedding = embedding_ratio(s.nu, nodes[target.id].nu, d);
        }
        compact_remap(loc);
        locs.push_back(std::move(loc));
    }
    return locs;
}
static bool global_lower_retired = false;
static Matrix selected_form_impl(int id, const std::vector<int> &pivots, int original, bool sparse,
                                 bool allow_coarse = true) {
    if (global_lower_retired)
        throw std::runtime_error("retired global factor read");
    const Node &s = nodes[id];
    int q = pivots.size(), d = s.d;
    auto locs = selected_locations(id, pivots, original);
    std::map<int, std::vector<int>> groups;
    for (int i = 0; i < int(locs.size()); i++)
        for (auto &b : rows[locs[i].rid].blocks)
            groups[b.target].push_back(i);
    Matrix answer(q, q);
    std::vector<int> gate_owner(s.branches.size(), -1);
    for (auto &group : groups) {
        check();
        int zid = group.first;
        const Node &zeta = nodes[zid];
        const auto &F = whole_jobs.at(whole_ids.at({zid, false})).form;
        int r = F.diagonal.size();
        if (!r)
            continue;
        double group_start = elapsed();
        std::vector<int> coarse_slots;
        if (allow_coarse)
            if (const auto *cached = coarse_cover(zid, locs, group.second, coarse_slots)) {
                Matrix C = upward_gram_gate(s, locs, group.second, zid, gate_owner);
                symmetric_check(C);
                double gates_at = elapsed();
                selected_gate_seconds += gates_at - group_start;
                coarse_accumulate(answer, *cached, locs, group.second, coarse_slots, C, r);
                selected_bilinear_seconds += elapsed() - gates_at;
                continue;
            }
        int width = 0;
        for (int i : group.second)
            width += locs[i].selected.size();
        Matrix Y(r, width), weighted;
        std::vector<int> addresses, owners;
        bool need_weighted = !square_forms || verify_square_forms;
        if (row_gather_mode == 2 && need_weighted)
            weighted = Matrix(r, width);
        int col = 0;
        for (int i : group.second) {
            const auto &loc = locs[i];
            auto B = end_shared_view(loc.original, loc.rid, zid);
            gather_end_block(B, loc.selected, loc.scalar, F.diagonal, Y,
                             row_gather_mode == 2 && need_weighted ? &weighted : nullptr, col);
            for (auto [to, fromcol] : loc.selected) {
                addresses.push_back(to);
                owners.push_back(i);
                col++;
            }
        }
        if (need_weighted && row_gather_mode != 2) {
            weighted = Y;
            for (int k = 0; k < r; k++)
                for (int j = 0; j < width; j++)
                    weighted.v[W(k) * width + j] = mul(F.diagonal[k], weighted.v[W(k) * width + j]);
        }
        double gathered = elapsed();
        selected_gather_seconds += gathered - group_start;
        Matrix C = upward_gram_gate(s, locs, group.second, zid, gate_owner);
        symmetric_check(C);
        double gates_at = elapsed();
        selected_gate_seconds += gates_at - gathered;
        if (sparse && tiled_or_sparse_accumulate(answer, Y, weighted, addresses, owners, C)) {
            // Result was accumulated directly into the lower triangle.
        } else if (square_forms) {
            auto gram = square_weighted_gram(Y, square_weights.at(zid), square_classes.tau);
            form_terms += W(r) * width * (width + 1) / 2;
            if (verify_square_forms) {
                auto old = dense(Y.v.data(), weighted.v.data(), width, width, r, true);
                for (int i = 0; i < width; i++)
                    for (int j = 0; j < width; j++) {
                        W at = W(std::max(i, j)) * width + std::min(i, j);
                        if (old[W(i) * width + j] != gram.v[at])
                            throw std::runtime_error("square-class versus full weighted Gram");
                    }
                square_form_comparisons++;
                square_form_entries += W(width) * width;
            }
            for (int i = 0; i < width; i++)
                for (int j = 0; j <= i; j++) {
                    int u = addresses[i], v = addresses[j];
                    if (u < v)
                        std::swap(u, v);
                    W to = W(u) * q + v;
                    answer.v[to] = plus(answer.v[to],
                                        mul(C.v[W(owners[i]) * C.c + owners[j]], gram.v[W(i) * width + j]));
                }
        } else if (!triangular_forms) {
            auto gram = dense(Y.v.data(), weighted.v.data(), width, width, r, true);
            form_terms += W(r) * width * width;
            for (int i = 0; i < width; i++)
                for (int j = 0; j < width; j++) {
                    W to = W(addresses[i]) * q + addresses[j];
                    answer.v[to] =
                        plus(answer.v[to], mul(C.v[W(owners[i]) * C.c + owners[j]], gram[W(i) * width + j]));
                }
        } else {
            // Each unordered coordinate pair contributes once. Mirror only the final
            // accumulated form. Tile conversion/product storage, including off-diagonal
            // products, without assuming square roots of diagonal weights in the field.
            constexpr int tile = 128;
            for (int a = 0; a < width; a += tile) {
                check();
                int na = std::min(tile, width - a);
                Matrix A(r, na);
                for (int k = 0; k < r; k++)
                    std::copy_n(Y.v.begin() + W(k) * width + a, na, A.v.begin() + W(k) * na);
                for (int b = 0; b <= a; b += tile) {
                    int nb = std::min(tile, width - b);
                    Matrix B(r, nb);
                    for (int k = 0; k < r; k++)
                        std::copy_n(weighted.v.begin() + W(k) * width + b, nb, B.v.begin() + W(k) * nb);
                    auto gram = dense(A.v.data(), B.v.data(), na, nb, r, true);
                    form_terms += W(r) * na * nb;
                    for (int i = 0; i < na; i++)
                        for (int j = 0; j < nb && (a != b || j <= i); j++) {
                            int u = addresses[a + i], v = addresses[b + j];
                            if (u < v)
                                std::swap(u, v);
                            W to = W(u) * q + v;
                            answer.v[to] = plus(answer.v[to], mul(C.v[W(owners[a + i]) * C.c + owners[b + j]],
                                                                  gram[W(i) * nb + j]));
                        }
                }
            }
        }
        selected_bilinear_seconds += elapsed() - gates_at;
    }
    if (sparse_gram_mode == 4)
        mirror_lower_blocked(answer);
    else if (sparse || square_forms || triangular_forms || (allow_coarse && coarse_cache_active))
        for (int i = 0; i < q; i++)
            for (int j = 0; j < i; j++)
                answer.v[W(j) * q + i] = answer.v[W(i) * q + j];
    symmetric_check(answer);
    return answer;
}
static Matrix selected_form(int id, const std::vector<int> &pivots, int original = -1) {
    auto value = selected_form_impl(id, pivots, original, sparse_gram_mode != 0);
    if (verify_coarse_cache) {
        auto expected = selected_form_impl(id, pivots, original, false, false);
        if (value.v != expected.v)
            throw std::runtime_error("coarse versus full selected form");
        coarse_checks++;
        coarse_checked_entries += value.v.size();
    }
    if (sparse_gram_mode && verify_sparse_gram) {
        auto expected = selected_form_impl(id, pivots, original, false);
        if (value.v != expected.v)
            throw std::runtime_error("sparse Gram versus whole form");
        sparse_comparisons++;
        sparse_compared_entries += value.v.size();
    }
    return value;
}
#include "congruence.hpp"
static bool congruence_enabled = false, verify_congruence = false;
static int congruence_panel = 32;
#include "compact_memory.hpp"
static void congruence_config() {
    symupdate_config();
    if (const char *p = std::getenv("AT_JACKSON_CONGRUENCE")) {
        std::string v = p;
        if (v != "0" && v != "1")
            throw std::runtime_error("congruence mode");
        congruence_enabled = v == "1";
    }
    if (congruence_enabled)
        congruence_panel = 64;
    verify_congruence = std::getenv("AT_JACKSON_VERIFY_CONGRUENCE") != nullptr;
    if (const char *p = std::getenv("AT_JACKSON_CLOSE_PANEL"))
        congruence_panel = std::stoi(p);
    if (congruence_panel < 1 || congruence_panel > 256 || (verify_congruence && !congruence_enabled) ||
        (congruence_enabled && (!std::getenv("AT_JACKSON_LIVE_BATCH") || !lean_end || dump_forms || P < 3 ||
                                !(P & 1) || P > 65535)))
        throw std::runtime_error("congruence closing configuration");
}
static void congruence_output(std::ostream &out) {
    symupdate_output(out);
    out << ",\"congruence_enabled\":" << (congruence_enabled ? "true" : "false")
        << ",\"congruence_panel\":" << congruence_panel << ",\"congruence_calls\":" << congruence_calls
        << ",\"congruence_checks\":" << congruence_checks
        << ",\"congruence_checked_entries\":" << congruence_checked_entries
        << ",\"congruence_dense_terms\":" << congruence_dense_terms
        << ",\"congruence_scalar_terms\":" << congruence_scalar_terms;
}
#include "pair_close.hpp"
#include "close_inverse.hpp"
#include "cached_pair.hpp"
#include "stream_wino_hook.hpp"
static U selected_trace_ready(const EndType &t, std::string &detail, PrincipalSelection pick,
                              double selection_seconds, Matrix *supplied_K = nullptr,
                              Matrix *supplied_J = nullptr) {
    sparse_stats = SparseGramStats{};
    end_gate_stats = EndGateStats{};
    gram_gate_stats = GramGateStats{};
    selected_gate_seconds = selected_bilinear_seconds = selected_gather_seconds = 0;
    double selected_at = elapsed(), begin = selected_at - selection_seconds;
    if (lean_end && !dump_forms)
        release_end_vector(pick.gram.v);
    Matrix K = supplied_K ? std::move(*supplied_K) : selected_form(t.left, pick.selected),
           J = supplied_J ? std::move(*supplied_J) : selected_form(t.dl, pick.selected, t.left);
    U scale = inv(upper_scale.at(t.left));
    for (U &x : J.v)
        x = mul(scale, x);
    double forms_at = elapsed();
    Matrix A, B;
    if (congruence_enabled && pair_close_enabled) {
        auto paired =
            cached_congruence_ldl_pair(pick, std::move(K), std::move(J), congruence_panel, verify_congruence);
        A = std::move(paired.first);
        B = std::move(paired.second);
    } else {
        A = congruence_enabled
                ? congruence_ldl_solve(pick, std::move(K), congruence_panel, verify_congruence)
                : ldl_solve(pick, lean_end && !dump_forms ? std::move(K) : K, congruence_panel);
        B = congruence_enabled
                ? congruence_ldl_solve(pick, std::move(J), congruence_panel, verify_congruence)
                : ldl_solve(pick, lean_end && !dump_forms ? std::move(J) : J, congruence_panel);
    }
    if (dump_forms && (A.v != solve(pick.gram, K).v || B.v != solve(pick.gram, J).v))
        throw std::runtime_error("LDL versus Gaussian solve");
    if (lean_end)
        release_end_vector(pick.triangle.v);
    Matrix M = lean_end ? stream_wino_final(std::move(B), A) : multiply(B, A);
    if (lean_end)
        release_end_vector(A.v);
    U value = 0;
    if (sparse_gram_mode == 4)
        value = trace_square_blocked(M);
    else
        for (int i = 0; i < M.r; i++)
            for (int j = 0; j < M.c; j++)
                value = plus(value, mul(M.v[W(i) * M.c + j], M.v[W(j) * M.c + i]));

    std::ostringstream out;
    out << "{\"nu\":" << t.nu << ",\"trace\":" << value << ",\"rank\":" << M.r
        << ",\"ambient\":" << nodes[t.left].D << ",\"candidates\":" << pick.candidates
        << ",\"passes\":" << pick.passes << ",\"queries\":" << pick.queries
        << ",\"projector_dot_terms\":" << pick.terms << ",\"pivots\":";
    array(out, pick.selected);
    if (dump_forms) {
        out << ",\"gram\":";
        output_matrix(out, pick.gram);
        out << ",\"square\":";
        output_matrix(out, K);
        out << ",\"dual\":";
        output_matrix(out, J);
    }
    out << ",\"selection_seconds\":" << selected_at - begin << ",\"forms_seconds\":" << forms_at - selected_at
        << ",\"closing_seconds\":" << elapsed() - forms_at
        << ",\"form_gate_seconds\":" << selected_gate_seconds
        << ",\"form_bilinear_seconds\":" << selected_bilinear_seconds
        << ",\"form_gather_seconds\":" << selected_gather_seconds << '}';
    detail = out.str();
    collect_sparse_stats();
    collect_end_gate_stats();
    collect_gram_gate_stats();
    return value;
}

static U selected_trace(const EndType &t, std::string &detail) {
    double begin = elapsed();
    auto pick = select_principal(t.left);
    double seconds = elapsed() - begin;
    return selected_trace_ready(t, detail, std::move(pick), seconds);
}
#include "accum_batch.hpp"
#include "select_global.hpp"

// Independent end algorithm: explicitly construct one full upper basis,
// apply both whole square operators, recover invariant coordinates, then Tr(M^2).
// Run before changing lower bases. This is a bounded control, never production.
static U upper_basis_control(const EndType &t, int n, W &nonzero) {
    Node &node = nodes[t.left];
    node.D = 0;
    node.g = 1;
    node.branches.clear();
    node.where.clear();
    node.ambient_norms.clear();
    build(t.left);
    Matrix X;
    X.r = node.D;
    X.c = node.q;
    X.v = node.X;
    Matrix A = folded(t.left, false, X);
    Matrix Z = riesz_ambient(t.left, t.dl, A, n);
    Matrix B = folded(t.dl, false, Z);
    Matrix Y = riesz_ambient(t.dl, t.left, B, n);
    U inverse = inv(similitude_ambient(t.left, t.dl, n));
    for (U &x : Y.v)
        x = mul(inverse, x);
    std::vector<U> picked(W(node.q) * node.q);
    for (int i = 0; i < node.q; i++)
        std::copy_n(Y.v.begin() + W(node.pivots[i]) * node.q, node.q, picked.begin() + W(i) * node.q);
    Matrix M(node.q, node.q);
    M.v = pivot_coordinates(node, std::move(picked), node.q);
    if (multiply(X, M).v != Y.v)
        throw std::runtime_error("upper control invariant reconstruction");
    U value = 0;
    nonzero = 0;
    for (int i = 0; i < M.r; i++)
        for (int j = 0; j < M.c; j++) {
            nonzero += M.v[W(i) * M.c + j] != 0;
            value = plus(value, mul(M.v[W(i) * M.c + j], M.v[W(j) * M.c + i]));
        }
    std::vector<U>().swap(node.X);
    std::vector<U>().swap(node.norms);
    std::vector<U>().swap(node.inorms);
    node.pivots.clear();
    return value;
}

// Hook-content formula for dim S_(nu transpose)(Q^m), reduced modulo P.
static U jackson_weight(Shape nu, int m) {
    if (part(nu, 0) > m)
        return 0;
    U result = 1;
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < part(nu, i); j++) {
            int hook = part(nu, i) - j;
            for (int k = i + 1; k < 8; k++)
                hook += part(nu, k) > j;
            result = mul(result, mul(number(m + i - j), inv(hook)));
        }
    return result;
}

#include "job_profile.hpp"
#include "scale_cache_target.hpp"
#include "prep_cache.hpp"
static bool demand_closure_row_needed(int);
static void demand_pack_factor(int, int, int, Matrix &);
#include "consume_prepare.hpp"
#include "demand_top.hpp"
#include "demand_closure.hpp"
#include "demand_pack.hpp"
#include "field_prepare.hpp"
