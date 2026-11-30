// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Called after the actual upper selection and all canonical Hodge pairings.
static bool demand_pack_active = false;
static W demand_pack_basis_released = 0, demand_pack_basis_nodes = 0;
static std::atomic<W> demand_pack_factors{0}, demand_pack_entries{0};
static void demand_pack_begin(int n, bool reference) {
    demand_pack_active = !reference;
    if (!demand_pack_active)
        return;
    if (!packed_reads_requested || packed_reads_ready || P > 65535 || align_lower)
        throw std::runtime_error("demand early packing configuration");
    packed_shared.resize(compose_jobs.size());
    std::set<int> needed;
    for (const auto &req : compact_requests) {
        needed.insert(rows[req.row].source);
        if (req.original >= 0)
            for (int t : rows[req.row].targets)
                if (!packed_hodge.emplace(std::make_pair(req.original, t), std::vector<uint16_t>{}).second)
                    throw std::runtime_error("duplicate demand packed Hodge factor");
    }
    if (n / 2 - 1 < 2)
        return;
    for (int id = 0; id < int(nodes.size()); id++)
        if (nodes[id].d == n / 2 - 1 && !needed.count(id) && !nodes[id].X.empty()) {
            auto w = whole_ids.find({id, false});
            if (w != whole_ids.end() && demand_closure_wholes[w->second] && !target_minor_active[id])
                continue;
            demand_pack_basis_released += sizeof(U) * nodes[id].X.capacity();
            demand_pack_basis_nodes++;
            std::vector<U>().swap(nodes[id].X);
        }
}
static void demand_pack_factor(int row, int original, int target, Matrix &factor) {
    if (!demand_pack_active)
        return;
    auto &packed = original < 0 ? packed_shared.at(compose_ids.at({row, target, false}))
                                : packed_hodge.at({original, target});
    if (!packed.empty())
        throw std::runtime_error("duplicate demand factor packing");
    W size = factor.v.size();
    pack_end_vector(factor.v, packed);
    if (packed.size() != size || factor.v.capacity())
        throw std::runtime_error("demand packed factor capacity");
    if (original < 0)
        packed_shared_bytes += 2 * packed.capacity();
    else
        packed_hodge_bytes += 2 * packed.capacity();
    demand_pack_factors++;
    demand_pack_entries += size;
    factor_spool_store(row, original, target);
}
static void demand_pack_output(std::ostream &out) {
    out << ",\"demand_pack_active\":" << (demand_pack_active ? "true" : "false")
        << ",\"demand_pack_basis_released\":" << demand_pack_basis_released
        << ",\"demand_pack_basis_nodes\":" << demand_pack_basis_nodes
        << ",\"demand_pack_factors\":" << demand_pack_factors
        << ",\"demand_pack_entries\":" << demand_pack_entries;
}
