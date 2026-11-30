// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// For a=b-1 and delta=1, F sum c_k F^k E^k E
// is sum c_k F^(k+1) E^(k+1). Contravariant GT norms turn
// the selected coefficients into one stacked weighted Gram product.
// Only the upward ladders are evaluated; all old normalizations are retained.
static bool gram_end_gate = false, verify_gram_end_gate = false;
static int gram_end_min_parents = 1;
struct GramGateStats {
    W groups = 0, fallback = 0, rows = 0, terms = 0, updates = 0, checks = 0, entries = 0;
};
static thread_local GramGateStats gram_gate_stats;
static std::atomic<W> gram_gate_groups{0}, gram_gate_fallback{0}, gram_gate_rows{0}, gram_gate_terms{0},
    gram_gate_updates{0}, gram_gate_checks{0}, gram_gate_entries{0};
static U middle_norm(Shape nu, Shape mu, Shape zeta, int d) {
    return mul(norm_factor(nu, mu, d + 1), norm_factor(mu, zeta, d));
}
static Matrix upward_gram_gate(const Node &s, const std::vector<SelectedLocation> &locs,
                               const std::vector<int> &group, int zid, std::vector<int> &owner) {
    const Node &zeta = nodes[zid];
    int d = s.d, t = group.size();
    if (!gram_end_gate || t < gram_end_min_parents) {
        gram_gate_stats.fallback++;
        return build_end_gate(s, locs, group, zid, owner);
    }
    const Node &first = nodes[s.branches[locs[group[0]].branch].id];
    int a = weight(first.nu) - weight(zeta.nu), b = weight(s.nu) - weight(first.nu);
    if (a < 0 || b != a + 1)
        throw std::runtime_error("upward Gram gate requires a=b-1");
    IndexedGateContext ctx(s.nu, zeta.nu, d);
    // Conservative per-worker allocation guard, including the dense conversion.
    if (2 * W(ctx.count) * t + W(t) * t > entry_limit) {
        gram_gate_stats.fallback++;
        return build_end_gate(s, locs, group, zid, owner);
    }
    std::vector<int> address(ctx.count, -1);
    std::vector<U> row_weights, left(t), right(t);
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
    if (verify_gram_end_gate) {
        Matrix old = assemble_end_gate(s, locs, group, zid, owner, false, false);
        if (C.v != old.v)
            throw std::runtime_error("upward weighted Gram versus complete end gate");
        gram_gate_stats.checks++;
        gram_gate_stats.entries += C.v.size();
    }
    return C;
}
static void collect_gram_gate_stats() {
    gram_gate_groups += gram_gate_stats.groups;
    gram_gate_fallback += gram_gate_stats.fallback;
    gram_gate_rows += gram_gate_stats.rows;
    gram_gate_terms += gram_gate_stats.terms;
    gram_gate_updates += gram_gate_stats.updates;
    gram_gate_checks += gram_gate_stats.checks;
    gram_gate_entries += gram_gate_stats.entries;
}
static void gram_gate_config() {
    if (const char *p = std::getenv("AT_JACKSON_GRAM_END_GATE")) {
        int v = std::stoi(p);
        if (v < 0 || v > 1)
            throw std::runtime_error("Gram end gate configuration");
        gram_end_gate = v;
    }
    if (const char *p = std::getenv("AT_JACKSON_GRAM_END_MIN_PARENTS")) {
        gram_end_min_parents = std::stoi(p);
        if (gram_end_min_parents < 1)
            throw std::runtime_error("Gram end gate parent threshold");
    }
    verify_gram_end_gate = std::getenv("AT_JACKSON_VERIFY_GRAM_END_GATE") != nullptr;
    if (verify_gram_end_gate && !gram_end_gate)
        throw std::runtime_error("Gram end gate verification requires active path");
}
static void gram_gate_output(std::ostream &out) {
    out << ",\"gram_end_gate\":" << (gram_end_gate ? "true" : "false")
        << ",\"gram_end_min_parents\":" << gram_end_min_parents
        << ",\"gram_gate_groups\":" << gram_gate_groups << ",\"gram_gate_fallback\":" << gram_gate_fallback
        << ",\"gram_gate_rows\":" << gram_gate_rows << ",\"gram_gate_terms\":" << gram_gate_terms
        << ",\"gram_gate_updates\":" << gram_gate_updates << ",\"gram_gate_checks\":" << gram_gate_checks
        << ",\"gram_gate_entries\":" << gram_gate_entries;
}
