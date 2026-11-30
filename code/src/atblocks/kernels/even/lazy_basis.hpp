// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Exact canonical source bases, constructed once at their first actual read.
// Every lazy node has already constructed (non-lazy) children. Upper layouts
// retain all branches; a missing basis never changes dimension or pivot order.
#include <memory>
static bool lazy_basis_active = false;
static std::vector<uint8_t> lazy_basis_nodes;
static std::vector<std::unique_ptr<std::once_flag>> lazy_basis_once;
static std::vector<std::vector<uint8_t>> lazy_branch_ready;
static W lazy_basis_planned = 0, lazy_basis_possible_entries = 0;
static std::atomic<W> lazy_basis_built{0}, lazy_basis_entries{0}, lazy_basis_ns{0};
static void lazy_basis_plan(int n, bool reference) {
    lazy_basis_active = !reference && n >= 8;
    lazy_basis_nodes.assign(nodes.size(), 0);
    lazy_branch_ready.resize(nodes.size());
    for (size_t i = 0; i < nodes.size(); i++)
        lazy_basis_once.emplace_back(new std::once_flag);
    if (!lazy_basis_active)
        return;
    for (int i = 0; i < int(nodes.size()); i++)
        if (full_basis[i] && nodes[i].d == n / 2 - 1 &&
            nodes[i].content == std::vector<int>(n / 2 - 1, n / 2)) {
            lazy_basis_nodes[i] = 1;
            lazy_basis_planned++;
            W D = 0;
            for (int c : nodes[i].child_ids)
                D += nodes[c].q;
            lazy_basis_possible_entries += D * nodes[i].q;
        }
    for (int i = 0; i < int(nodes.size()); i++)
        if (lazy_basis_nodes[i])
            for (int c : nodes[i].child_ids)
                if (lazy_basis_nodes[c])
                    throw std::runtime_error("nested lazy basis");
}
static void lazy_basis_ensure(int id) {
    if (!lazy_basis_nodes.at(id))
        return;
    std::call_once(*lazy_basis_once[id], [&] {
        auto &z = nodes[id];
        if (z.D || !z.X.empty() || !z.branches.empty())
            throw std::runtime_error("lazy basis already initialized");
        auto start = std::chrono::steady_clock::now();
        bc_build(id);
        if (z.X.size() != W(z.D) * z.q || z.norms.size() != size_t(z.q))
            throw std::runtime_error("lazy canonical basis shape");
        lazy_basis_built++;
        lazy_basis_entries += z.X.size();
        lazy_basis_ns +=
            std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - start)
                .count();
    });
}
static void lazy_basis_initial(int id) {
    if (lazy_basis_nodes.at(id))
        return;
    if (full_basis[id]) {
        bc_build(id);
        return;
    }
    bool lazy_children = false;
    for (int c : nodes[id].child_ids)
        lazy_children |= bool(lazy_basis_nodes[c]);
    if (!lazy_children) {
        build_layout(id);
        return;
    }
    auto &z = nodes[id];
    for (int c : z.child_ids) {
        U f = norm_factor(z.nu, nodes[c].nu, z.d);
        z.where[nodes[c].nu] = z.branches.size();
        z.branches.push_back({c, z.D, f});
        z.D += nodes[c].q;
    }
    z.ambient_norms.resize(z.D);
    lazy_branch_ready[id].assign(z.branches.size(), 0);
}
static void lazy_basis_branch(int id, int bi) {
    if (lazy_branch_ready.at(id).empty())
        return;
    // An upper node belongs to a single selection job. Shared child construction
    // is synchronized with call_once; these per-parent writes have one owner.
    if (lazy_branch_ready[id].at(bi))
        return;
    auto &z = nodes[id];
    auto b = z.branches.at(bi);
    lazy_basis_ensure(b.id);
    const auto &c = nodes[b.id];
    if (c.norms.size() != size_t(c.q))
        throw std::runtime_error("lazy child norms absent");
    for (int j = 0; j < c.q; j++)
        z.ambient_norms[b.off + j] = mul(b.factor, c.norms[j]);
    lazy_branch_ready[id][bi] = 1;
}
static void lazy_basis_output(std::ostream &out) {
    out << ",\"lazy_basis_active\":" << (lazy_basis_active ? "true" : "false")
        << ",\"lazy_basis_planned\":" << lazy_basis_planned << ",\"lazy_basis_built\":" << lazy_basis_built
        << ",\"lazy_basis_possible_entries\":" << lazy_basis_possible_entries
        << ",\"lazy_basis_entries\":" << lazy_basis_entries
        << ",\"lazy_basis_worker_seconds\":" << lazy_basis_ns.load() / 1.e9;
}
