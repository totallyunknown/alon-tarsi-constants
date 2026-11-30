// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Pure scalars depend on shape/row identity and the process-wide fixed field.
static thread_local std::unordered_map<W, U> minor_lower_scale_cache;
static std::atomic<W> minor_scale_top_evaluations{0}, minor_scale_old_top_evaluations{0};
static std::atomic<W> minor_scale_lower_evaluations{0}, minor_scale_lower_hits{0}, minor_scale_checks{0};
static bool minor_scale_verify = std::getenv("AT_JACKSON_MINOR_SCALE_VERIFY") != nullptr;
static U minor_scale_lower(int rid, int zid, int d) {
    W key = (W(rid) << 32) | unsigned(zid);
    auto it = minor_lower_scale_cache.find(key);
    if (it != minor_lower_scale_cache.end()) {
        minor_scale_lower_hits++;
        return it->second;
    }
    const auto &eta = nodes[rows[rid].source];
    const auto &z = nodes[zid];
    U value = mul(context_scale(eta.nu, z.nu, d, d - 1), norm_factor(eta.nu, z.nu, d));
    // Bounded per worker, exact recomputation on a miss after clearing.
    if (minor_lower_scale_cache.size() >= 262144)
        minor_lower_scale_cache.clear();
    minor_lower_scale_cache.emplace(key, value);
    minor_scale_lower_evaluations++;
    return value;
}
static void minor_scale_output(std::ostream &out) {
    out << ",\"minor_scale_top_evaluations\":" << minor_scale_top_evaluations
        << ",\"minor_scale_old_top_evaluations\":" << minor_scale_old_top_evaluations
        << ",\"minor_scale_lower_evaluations\":" << minor_scale_lower_evaluations
        << ",\"minor_scale_lower_hits\":" << minor_scale_lower_hits
        << ",\"minor_scale_checks\":" << minor_scale_checks;
}
static Matrix target_raw_form(int id, const std::vector<int> &pivots) {
    check();
    const Node &s = nodes[id];
    const int d = s.d, q = s.q;
    if (pivots.size() != size_t(q))
        throw std::runtime_error("input minor canonical basis shape");
    // Entries: branch-local coordinate, canonical pivot index.
    std::vector<std::vector<std::pair<int, int>>> selected(s.branches.size());
    std::vector<bool> seen(s.D, false);
    for (int j = 0; j < q; j++) {
        int p = pivots[j];
        if (p < 0 || p >= s.D || seen[p])
            throw std::runtime_error("input minor pivot coordinates");
        seen[p] = true;
        bool found = false;
        for (int bi = 0; bi < int(s.branches.size()); bi++) {
            auto br = s.branches[bi];
            if (p >= br.off && p < br.off + nodes[br.id].q) {
                selected[bi].push_back({p - br.off, j});
                found = true;
                break;
            }
        }
        if (!found)
            throw std::runtime_error("input minor pivot branch");
    }
    std::map<int, std::vector<std::pair<int, int>>> groups;
    for (int bi = 0; bi < int(s.branches.size()); bi++) {
        int rid = row_ids.at({s.branches[bi].id, (1 << (d - 1)) - 1});
        for (const auto &block : rows[rid].blocks)
            groups[block.target].push_back({bi, rid});
    }
    std::vector<U> branch_scale(s.branches.size()), branch_ratio(s.branches.size());
    for (int bi = 0; bi < int(s.branches.size()); bi++)
        if (!selected[bi].empty()) {
            const auto &eta = nodes[s.branches[bi].id];
            branch_scale[bi] = context_scale(s.nu, eta.nu, d, d);
            branch_ratio[bi] = embedding_ratio(s.nu, eta.nu, d);
            minor_scale_top_evaluations++;
        }
    Matrix M(q, q);
    for (const auto &group : groups) {
        check();
        int zid = group.first;
        const Node &z = nodes[zid];
        const auto &all = group.second;
        std::vector<std::pair<int, int>> parents;
        int t = 0;
        for (auto p : all)
            if (!selected[p.first].empty()) {
                parents.push_back(p);
                t += selected[p.first].size();
            }
        if (!t)
            continue;
        W old_input = 0;
        for (auto p : all)
            old_input += W(z.q) * q * nodes[s.branches[p.first].id].q;
        input_minor_old_input_terms += old_input;
        input_minor_old_lift_terms += W(z.q) * q * t;
        input_minor_old_gate_terms += W(parents.size()) * all.size() * z.q * q;
        Matrix left(z.q, t), right(z.q, t), mix(parents.size(), parents.size());
        std::vector<int> index(t), parent(t), local(t), owner(s.branches.size(), -1);
        std::vector<U> scale(parents.size());
        int col = 0;
        for (int h = 0; h < int(parents.size()); h++)
            owner[parents[h].first] = h;
        for (int h = 0; h < int(parents.size()); h++) {
            int bi = parents[h].first, rid = parents[h].second;
            const Node &eta = nodes[s.branches[bi].id];
            const Block *L = row_block(rid, zid);
            if (!L)
                throw std::runtime_error("input minor local block");
            const Matrix &K = composed(rid, zid, false);
            scale[h] = mul(branch_scale[bi], minor_scale_lower(rid, zid, d));
            U ratio = branch_ratio[bi];
            minor_scale_old_top_evaluations++;
            if (minor_scale_verify) {
                U old_scale = mul(context_scale(s.nu, eta.nu, d, d),
                                  mul(context_scale(eta.nu, z.nu, d, d - 1), norm_factor(eta.nu, z.nu, d)));
                if (scale[h] != old_scale || ratio != embedding_ratio(s.nu, eta.nu, d))
                    throw std::runtime_error("shared lower normalization mismatch");
                minor_scale_checks++;
            }
            for (auto g : gate(s.nu, eta.nu, z.nu, d, 1)) {
                auto it = s.where.find(g.first);
                if (it == s.where.end())
                    continue;
                int to = owner[it->second];
                if (to >= 0)
                    mix.v[W(to) * parents.size() + h] = mul(ratio, g.second);
            }
            for (auto p : selected[bi]) {
                index[col] = p.second;
                parent[col] = h;
                local[col] = p.first;
                for (int r = 0; r < z.q; r++) {
                    left.v[W(r) * t + col] = L->A[W(r) * eta.q + p.first];
                    right.v[W(r) * t + col] = mul(z.norms[r], K.v[W(r) * eta.q + p.first]);
                }
                col++;
            }
        }
        if (col != t)
            throw std::runtime_error("input minor column count");
        auto values = dense(left.v.data(), right.v.data(), t, t, z.q, true);
        input_minor_product_terms += W(t) * t * z.q;
        input_minor_gather_entries += 2 * W(z.q) * t;
        for (int j = 0; j < t; j++) {
            int h = parent[j];
            const Node &lam = nodes[s.branches[parents[h].first].id];
            U f = mul(scale[h], lam.inorms[local[j]]);
            for (int i = 0; i < t; i++) {
                U a = mul(f, mix.v[W(h) * parents.size() + parent[i]]);
                if (!a)
                    continue;
                W pos = W(index[j]) * q + index[i];
                M.v[pos] = plus(M.v[pos], mul(a, values[W(j) * t + i]));
            }
        }
        input_minor_accum_entries += W(t) * t;
        input_minor_groups++;
    }
    // H_S M is symmetric. This is independent of the following reconstruction.
    for (int i = 0; i < q; i++)
        for (int j = 0; j < i; j++)
            if (mul(s.ambient_norms[pivots[i]], M.v[W(i) * q + j]) !=
                mul(s.ambient_norms[pivots[j]], M.v[W(j) * q + i]))
                throw std::runtime_error("input minor weighted symmetry");
    for (int i = 0; i < q; i++)
        for (int j = 0; j < q; j++)
            M.v[W(i) * q + j] = mul(s.ambient_norms[pivots[i]], M.v[W(i) * q + j]);
    symmetric_check(M);
    return M;
}
