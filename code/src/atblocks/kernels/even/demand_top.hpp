// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// The upper selection is fixed before any local operators are evaluated.
// A top whole operator is used only by a requested compact local factor.
// Lower stages and the basis dependency closure remain unchanged.
static std::vector<uint8_t> demand_top_keep, demand_top_done;
static W demand_top_kept = 0, demand_top_skipped = 0, demand_top_q2_avoided = 0, demand_top_q3_avoided = 0;
static W demand_top_q2_kept = 0, demand_top_q3_kept = 0, demand_top_checks = 0;
static bool demand_top_reference_fallback = false;
static std::vector<int> demand_top_skipped_nodes;
static void demand_top_plan(int n, bool reference) {
    demand_top_keep.assign(nodes.size(), 1);
    demand_top_done.assign(nodes.size(), 0);
    demand_top_reference_fallback = reference;
    std::set<int> needed;
    for (const auto &req : compact_requests)
        for (int t : rows[req.row].targets)
            needed.insert(t);
    for (const auto &w : whole_jobs) {
        const auto &z = nodes[w.node];
        if (z.d != n / 2 - 1)
            continue;
        if (!reference && target_minor_active[w.node] && !needed.count(w.node)) {
            demand_top_keep[w.node] = 0;
            demand_top_skipped++;
            demand_top_skipped_nodes.push_back(w.node);
            demand_top_q2_avoided += W(z.q) * z.q;
            demand_top_q3_avoided += W(z.q) * z.q * z.q;
        } else {
            demand_top_kept++;
            demand_top_q2_kept += W(z.q) * z.q;
            demand_top_q3_kept += W(z.q) * z.q * z.q;
        }
    }
    // Every omitted node is an output carrier only, never a basis source.
    for (const auto &row : rows)
        if (!demand_top_keep[row.source])
            throw std::runtime_error("demand top omitted source");
    for (const auto &z : nodes)
        for (int c : z.child_ids)
            if (!demand_top_keep[c])
                throw std::runtime_error("demand top omitted child");
    for (int t : needed)
        if (!demand_top_keep[t])
            throw std::runtime_error("demand top omitted requested target");
}
static void demand_top_check_factors() {
    for (const auto &req : compact_requests)
        for (int t : rows[req.row].targets) {
            if (!demand_top_keep.at(t) || !demand_top_done.at(t))
                throw std::runtime_error("demand top missing requested operator");
            demand_top_checks++;
        }
    for (int t : demand_top_skipped_nodes) {
        const auto &w = whole_jobs.at(whole_ids.at({t, false}));
        if (demand_top_done[t] || !w.value.v.empty() || !w.form.rows.v.empty() || !w.form.diagonal.empty())
            throw std::runtime_error("demand top unexpected skipped value");
    }
}
static void demand_top_output(std::ostream &out) {
    out << ",\"demand_top_kept\":" << demand_top_kept << ",\"demand_top_skipped\":" << demand_top_skipped
        << ",\"demand_top_q2_avoided\":" << demand_top_q2_avoided
        << ",\"demand_top_q3_avoided\":" << demand_top_q3_avoided
        << ",\"demand_top_q2_kept\":" << demand_top_q2_kept
        << ",\"demand_top_q3_kept\":" << demand_top_q3_kept << ",\"demand_top_checks\":" << demand_top_checks
        << ",\"demand_top_reference_fallback\":" << (demand_top_reference_fallback ? "true" : "false")
        << ",\"demand_top_skipped_nodes\":";
    array(out, demand_top_skipped_nodes);
}
