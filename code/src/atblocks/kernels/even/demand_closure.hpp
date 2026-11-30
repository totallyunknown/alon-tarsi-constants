// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Exact dependency closure of the local actions actually requested above.
// This marks whole local row families, not individual numerical nonzeros.
static std::vector<uint8_t> demand_closure_rows, demand_closure_wholes, demand_closure_composed;
static W demand_closure_rows_skipped = 0, demand_closure_row_entries_avoided = 0;
static W demand_closure_wholes_skipped = 0, demand_closure_composed_skipped = 0,
         demand_closure_composed_entries_avoided = 0;
static bool demand_closure_row_needed(int r) {
    return demand_closure_rows.at(r);
}
static void demand_closure_plan(int n, bool reference) {
    demand_top_plan(n, reference);
    demand_closure_rows.assign(rows.size(), reference);
    demand_closure_wholes.assign(whole_jobs.size(), reference);
    demand_closure_composed.assign(compose_jobs.size(), reference);
    if (reference)
        return;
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
            throw std::runtime_error("demand closure only J");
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
    for (const auto &req : compact_requests) {
        const auto &r = rows[req.row];
        const auto &src = nodes[r.source];
        if (src.d > 1)
            for (int child : src.child_ids) {
                auto it = row_ids.find({child, r.mask & ((1 << (src.d - 1)) - 1)});
                if (it != row_ids.end())
                    row(it->second);
            }
        for (int t : r.targets) {
            whole(whole_ids.at({t, false}));
            demand_closure_composed.at(compose_ids.at({req.row, t, false})) = 1;
        }
    }
    for (size_t i = 0; i < rows.size(); i++)
        if (nodes[rows[i].source].d < n / 2 - 1 && !demand_closure_rows[i]) {
            demand_closure_rows_skipped++;
            for (int t : rows[i].targets)
                demand_closure_row_entries_avoided += W(nodes[rows[i].source].q) * nodes[t].q;
        }
    for (size_t i = 0; i < whole_jobs.size(); i++) {
        if (!demand_closure_wholes[i])
            demand_closure_wholes_skipped++;
        if (nodes[whole_jobs[i].node].d == n / 2 - 1 &&
            demand_closure_wholes[i] != demand_top_keep[whole_jobs[i].node])
            throw std::runtime_error("demand closure disagrees with top plan");
    }
    for (size_t i = 0; i < compose_jobs.size(); i++)
        if (nodes[compose_jobs[i].target].d < n / 2 - 1 && !demand_closure_composed[i]) {
            demand_closure_composed_skipped++;
            const auto &c = compose_jobs[i];
            demand_closure_composed_entries_avoided += W(nodes[c.target].q) * nodes[rows[c.row].source].q;
        }
}
static void demand_closure_output(std::ostream &out) {
    out << ",\"demand_closure_rows_skipped\":" << demand_closure_rows_skipped
        << ",\"demand_closure_row_entries_avoided\":" << demand_closure_row_entries_avoided
        << ",\"demand_closure_wholes_skipped\":" << demand_closure_wholes_skipped
        << ",\"demand_closure_composed_skipped\":" << demand_closure_composed_skipped
        << ",\"demand_closure_composed_entries_avoided\":" << demand_closure_composed_entries_avoided;
}
