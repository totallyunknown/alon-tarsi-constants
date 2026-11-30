// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Basis-free lower target forms. Included after the upper projector selector.
// For invariant Y, Y=P E_S G^-1 H_S Y[S], G=(H P)[S,S].
// If K=(H Theta)[S,S]=F^T D F, use B=F G^-1 H_S Y[S].
static std::vector<bool> target_minor_active;
static std::vector<std::vector<int>> target_minor_pivots;
static bool target_minor_reference = false;
static std::atomic<W> target_minor_count{0}, target_minor_basis_avoided{0}, target_minor_checked{0};
static std::atomic<W> target_minor_selection_ns{0}, target_minor_forms_ns{0}, target_minor_transform_ns{0};
static void target_minor_plan(int n, bool reference) {
    target_minor_reference = reference;
    target_minor_active.assign(nodes.size(), false);
    target_minor_pivots.resize(nodes.size());
    for (const auto &w : whole_jobs) {
        const auto &z = nodes[w.node];
        if (z.d != n / 2 - 1 || z.d == 1)
            continue;
        if (w.hole || z.content != std::vector<int>(z.d, z.d))
            throw std::runtime_error("target minor needs whole J geometry");
        target_minor_active[w.node] = true;
    }
    // Omitted nodes may be output carriers only, never a basis dependency or
    // the source of another local operator in this plan.
    for (const auto &z : nodes)
        for (int c : z.child_ids)
            if (target_minor_active[c])
                throw std::runtime_error("target minor basis still needed by parent");
    for (const auto &r : rows)
        if (target_minor_active[r.source])
            throw std::runtime_error("target minor basis still needed as source");
    if (!reference)
        for (int i = 0; i < int(nodes.size()); i++)
            if (target_minor_active[i]) {
                full_basis[i] = false;
                nodes[i].g = nodes[i].d;
            }
}
static const std::vector<int> &target_output_pivots(int id) {
    return target_minor_active.at(id) ? target_minor_pivots.at(id) : nodes[id].pivots;
}

#include "scale_cache_raw.hpp"

static void target_minor_build(int wid) {
    auto &w = whole_jobs[wid];
    const auto &z = nodes[w.node];
    int q = z.q;
    if (!target_minor_active.at(w.node))
        throw std::runtime_error("unexpected basis-free whole job");
    auto begin = std::chrono::steady_clock::now();
    auto pick = select_principal(w.node, false);
    target_minor_selection_ns +=
        std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - begin)
            .count();
    target_minor_pivots[w.node] = pick.selected;
    begin = std::chrono::steady_clock::now();
    Matrix K = target_raw_form(w.node, pick.selected);
    if (target_minor_reference) {
        // Independent canonical whole operator. C are the canonical coordinates
        // of P E_S; C^T diag(norms) A C must equal the raw selected form K.
        build_whole(wid);
        Matrix C(q, q);
        for (int i = 0; i < q; i++)
            for (int j = 0; j < q; j++)
                C.v[W(i) * q + j] = mul(
                    z.inorms[i], mul(z.X[W(pick.selected[j]) * q + i], z.ambient_norms[pick.selected[j]]));
        Matrix weighted = multiply(w.value, C);
        for (int i = 0; i < q; i++)
            for (int j = 0; j < q; j++)
                weighted.v[W(i) * q + j] = mul(z.norms[i], weighted.v[W(i) * q + j]);
        auto expected = dense(C.v.data(), weighted.v.data(), q, q, q, true);
        if (expected != K.v)
            throw std::runtime_error("basis-free target form versus canonical whole");
        target_minor_checked += K.v.size();
    }
    auto F = symmetric_factor(std::move(K));
    target_minor_forms_ns +=
        std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - begin)
            .count();
    begin = std::chrono::steady_clock::now();
    if (F.rows.r) {
        Matrix rhs(q, F.rows.r);
        for (int i = 0; i < q; i++)
            for (int j = 0; j < F.rows.r; j++)
                rhs.v[W(i) * rhs.c + j] = F.rows.v[W(j) * q + i];
        // LDL-only selection stores the matrix dimension in the triangle.
        pick.gram.r = q;
        pick.gram.c = q;
        auto solved = ldl_solve(pick, std::move(rhs), 32);
        for (int j = 0; j < F.rows.r; j++)
            for (int i = 0; i < q; i++)
                F.rows.v[W(j) * q + i] =
                    mul(solved.v[W(i) * solved.c + j], z.ambient_norms[pick.selected[i]]);
    }
    w.form = std::move(F);
    target_minor_count++;
    if (!target_minor_reference)
        target_minor_basis_avoided += W(z.D) * q;
    target_minor_transform_ns +=
        std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - begin)
            .count();
}
static void target_minor_reference_rows(int n, int threads) {
    std::vector<int> jobs;
    for (int r = 0; r < int(rows.size()); r++)
        if (nodes[rows[r].source].d == n / 2 - 1) {
            rows[r].blocks.clear();
            jobs.push_back(r);
        }
    tower_jobs(jobs, threads, [](int r) { local(r); });
}
static void target_minor_output(std::ostream &out) {
    out << ",\"target_minor_nodes\":" << target_minor_count
        << ",\"target_minor_basis_entries_avoided\":" << target_minor_basis_avoided
        << ",\"target_minor_checked_entries\":" << target_minor_checked
        << ",\"target_minor_reference\":" << (target_minor_reference ? "true" : "false")
        << ",\"target_minor_selection_seconds\":" << target_minor_selection_ns.load() / 1.e9
        << ",\"target_minor_forms_seconds\":" << target_minor_forms_ns.load() / 1.e9
        << ",\"target_minor_transform_seconds\":" << target_minor_transform_ns.load() / 1.e9;
}
