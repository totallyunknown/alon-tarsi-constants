// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Separate receiver workspace.
#include "receiver_bound.hpp"
static bool receiver_enabled = true;
static W receiver_planned_groups = 0, receiver_largest_weight = 0, receiver_old_largest_weight = 0,
         receiver_box_peak = 0, receiver_parent_peak = 0, receiver_group_peak = 0;
static std::atomic<W> receiver_checked_groups{0};
static void receiver_config() {
    if (const char *s = std::getenv("AT_JACKSON_RECEIVER_WORK")) {
        std::string v = s;
        if (v != "0" && v != "1")
            throw std::runtime_error("receiver work flag");
        receiver_enabled = v == "1";
    }
    if (receiver_enabled &&
        (!gram_end_gate || gram_end_min_parents != 1 || !shared_gate_scales || verify_gram_end_gate))
        throw std::runtime_error("receiver work configuration");
}
static void receiver_output(std::ostream &out) {
    out << ",\"receiver_enabled\":" << (receiver_enabled && global_enabled ? "true" : "false")
        << ",\"receiver_planned_groups\":" << receiver_planned_groups
        << ",\"receiver_checked_groups\":" << receiver_checked_groups
        << ",\"receiver_largest_weight\":" << receiver_largest_weight
        << ",\"receiver_old_largest_weight\":" << receiver_old_largest_weight
        << ",\"receiver_box_peak\":" << receiver_box_peak
        << ",\"receiver_parent_peak\":" << receiver_parent_peak
        << ",\"receiver_group_peak\":" << receiver_group_peak;
}
static Matrix receiver_gram_gate(const Node &s, const std::vector<SelectedLocation> &locs,
                                 const std::vector<int> &group, int zid) {
    const Node &zeta = nodes[zid];
    int d = s.d, t = group.size();
    auto bound = at_receiver_bound(s.nu, zeta.nu, d, locs.size(), t);
    const Node &first = nodes[s.branches[locs[group[0]].branch].id];
    int a = weight(first.nu) - weight(zeta.nu), b = weight(s.nu) - weight(first.nu);
    if (a < 0 || b != a + 1)
        throw std::runtime_error("upward Gram gate requires a=b-1");
    IndexedGateContext ctx(s.nu, zeta.nu, d);
    // Conservative per-worker allocation guard, including the dense conversion.
    if (ctx.count != int(bound.box) || 2 * bound.box * t + W(t) * t > entry_limit)
        throw std::runtime_error("receiver Gram entry admission");
    ctx.edges.reserve(W(d) * ctx.count);
    ctx.touched.reserve(ctx.count);
    std::vector<int> address(ctx.count, -1);
    std::vector<U> row_weights, left(t), right(t);
    row_weights.reserve(ctx.count);
    Matrix V;
    V.c = t;
    V.v.reserve(W(ctx.count) * t);
    for (int col = 0; col < t; col++) {
        check();
        int eta = group[col];
        const auto &loc = locs[eta];
        auto br = s.branches[loc.branch];
        const Node &en = nodes[br.id];
        if (weight(en.nu) != weight(first.nu))
            throw std::runtime_error("upward Gram mixed input weights");
        U scale = shared_gate_scales ? mul(loc.outer_scale, common_gate_scales.at({loc.rid, zid}))
                                     : mul(br.factor, mul(context_scale(s.nu, en.nu, d, d),
                                                          mul(context_scale(en.nu, zeta.nu, d, d - 1),
                                                              norm_factor(en.nu, zeta.nu, d))));
        left[col] = mul(scale, inv(middle_norm(s.nu, en.nu, zeta.nu, d)));
        right[col] = shared_gate_scales ? loc.embedding : embedding_ratio(s.nu, en.nu, d);
        IndexedGateContext::State v{{ctx.index(en.nu), 1}};
        U coefficient = (a & 1) ? P - 1 : 1;
        for (int j = 1; j <= a + 1; j++) {
            check();
            v = ctx.apply(v, 1);
            if (v.capacity() > bound.box)
                throw std::runtime_error("receiver state capacity");
            if (v.empty())
                break;
            for (auto x : v) {
                int row = address[x.first];
                if (row < 0) {
                    row = V.r++;
                    address[x.first] = row;
                    V.v.resize(W(V.r) * t);
                    row_weights.push_back(
                        mul(coefficient, middle_norm(s.nu, ctx.shape(x.first), zeta.nu, d)));
                }
                V.v[W(row) * t + col] = x.second;
            }
            coefficient = minus(0, mul(coefficient, mul(small_inv[j], small_inv[j + 1])));
        }
    }
    Matrix weighted = V;
    for (int i = 0; i < V.r; i++)
        for (int j = 0; j < t; j++)
            weighted.v[W(i) * t + j] = mul(row_weights[i], weighted.v[W(i) * t + j]);
    auto values = dense(V.v.data(), weighted.v.data(), t, t, V.r, true);
    Matrix C(locs.size(), locs.size());
    for (int i = 0; i < t; i++)
        for (int j = 0; j < t; j++)
            C.v[W(group[i]) * C.c + group[j]] = mul(left[i], mul(right[j], values[W(i) * t + j]));
    gram_gate_stats.groups++;
    gram_gate_stats.rows += V.r;
    gram_gate_stats.terms += W(t) * t * V.r;
    gram_gate_stats.updates += ctx.updates;
    if (ctx.ranges.capacity() != 2 * bound.box || ctx.accumulator.capacity() != bound.box ||
        ctx.stamp.capacity() != bound.box || ctx.touched.capacity() != bound.box ||
        ctx.edges.capacity() != W(d) * bound.box || address.capacity() != bound.box ||
        row_weights.capacity() != bound.box || left.capacity() != W(t) || right.capacity() != W(t) ||
        V.v.capacity() != bound.box * t || weighted.v.capacity() != W(V.r) * t ||
        values.capacity() != W(t) * t || C.v.capacity() != W(locs.size()) * locs.size())
        throw std::runtime_error("receiver exact array capacity");
    receiver_checked_groups++;
    return C;
}
