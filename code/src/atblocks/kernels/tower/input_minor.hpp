// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Ordinary J operators satisfy Theta=P Theta P. Restrict both
// ambient coordinates first, then recover the canonical representation.
// Included after legacy_build_whole; hole operators use the old path.
static bool input_minor_enabled = true, input_minor_verify = false;
static std::atomic<W> input_minor_jobs{0}, input_minor_groups{0}, input_minor_checks{0},
    input_minor_checked_entries{0};
static std::atomic<W> input_minor_raw_checks{0}, input_minor_raw_entries{0}, input_minor_product_terms{0};
static std::atomic<W> input_minor_old_input_terms{0}, input_minor_old_lift_terms{0},
    input_minor_old_gate_terms{0};
static std::atomic<W> input_minor_gather_entries{0}, input_minor_accum_entries{0};
static Matrix whole_input_minor(int id) {
    check();
    const Node &s = nodes[id];
    const int d = s.d, q = s.q;
    if (s.pivots.size() != size_t(q) || s.X.size() != W(s.D) * q)
        throw std::runtime_error("input minor canonical basis shape");
    // Entries: branch-local coordinate, canonical pivot index.
    std::vector<std::vector<std::pair<int, int>>> selected(s.branches.size());
    std::vector<bool> seen(s.D, false);
    for (int j = 0; j < q; j++) {
        int p = s.pivots[j];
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
            scale[h] = mul(context_scale(s.nu, eta.nu, d, d),
                           mul(context_scale(eta.nu, z.nu, d, d - 1), norm_factor(eta.nu, z.nu, d)));
            U ratio = embedding_ratio(s.nu, eta.nu, d);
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
            if (mul(s.ambient_norms[s.pivots[i]], M.v[W(i) * q + j]) !=
                mul(s.ambient_norms[s.pivots[j]], M.v[W(j) * q + i]))
                throw std::runtime_error("input minor weighted symmetry");
    if (input_minor_verify && q <= 64 && s.D <= 512) {
        Matrix E(s.D, q);
        for (int i = 0; i < q; i++)
            E.v[W(s.pivots[i]) * q + i] = 1;
        if (folded_pivot_rows(id, false, E).v != M.v)
            throw std::runtime_error("input minor versus coordinate-vector folding");
        input_minor_raw_checks++;
        input_minor_raw_entries += M.v.size();
    }
    // R=X[S,:], G=diag(norms), H_S=diag(ambient norms at S).
    // M=R A G^-1 R^T H_S, hence A=R^-1 M H_S^-1 R^-T G.
    auto C = pivot_coordinates(s, std::move(M.v), q);
    std::vector<U> transpose(W(q) * q);
    for (int i = 0; i < q; i++) {
        U f = inv(s.ambient_norms[s.pivots[i]]);
        for (int j = 0; j < q; j++)
            transpose[W(i) * q + j] = mul(f, C[W(j) * q + i]);
    }
    std::vector<U>().swap(C);
    auto solved = pivot_coordinates(s, std::move(transpose), q);
    Matrix A(q, q);
    for (int i = 0; i < q; i++)
        for (int j = 0; j < q; j++)
            A.v[W(i) * q + j] = mul(solved[W(j) * q + i], s.norms[j]);
    for (int i = 0; i < q; i++)
        for (int j = 0; j < i; j++)
            if (mul(s.norms[i], A.v[W(i) * q + j]) != mul(s.norms[j], A.v[W(j) * q + i]))
                throw std::runtime_error("input minor canonical symmetry");
    input_minor_jobs++;
    return A;
}
static void build_whole(int wid) {
    auto &job = whole_jobs[wid];
    const auto &node = nodes[job.node];
    if (!input_minor_enabled || job.hole || node.d == 1) {
        legacy_build_whole(wid);
        return;
    }
    auto answer = whole_input_minor(job.node);
    if (input_minor_verify) {
        legacy_build_whole(wid);
        if (answer.v != job.value.v)
            throw std::runtime_error("input minor versus whole canonical matrix");
        input_minor_checks++;
        input_minor_checked_entries += answer.v.size();
    }
    job.value = std::move(answer);
}
static void input_minor_config() {
    if (const char *p = std::getenv("AT_JACKSON_INPUT_MINOR")) {
        std::string s = p;
        if (s != "0" && s != "1")
            throw std::runtime_error("input minor configuration");
        input_minor_enabled = s == "1";
    }
    if (const char *p = std::getenv("AT_JACKSON_VERIFY_INPUT_MINOR")) {
        std::string s = p;
        if (s != "0" && s != "1")
            throw std::runtime_error("input minor verification configuration");
        input_minor_verify = s == "1";
    }
    if (input_minor_verify && !input_minor_enabled)
        throw std::runtime_error("input minor verification requires enabled path");
}
static void input_minor_output(std::ostream &out) {
    out << ",\"input_minor_enabled\":" << (input_minor_enabled ? "true" : "false")
        << ",\"input_minor_verify\":" << (input_minor_verify ? "true" : "false")
        << ",\"input_minor_jobs\":" << input_minor_jobs << ",\"input_minor_groups\":" << input_minor_groups
        << ",\"input_minor_checks\":" << input_minor_checks
        << ",\"input_minor_checked_entries\":" << input_minor_checked_entries
        << ",\"input_minor_raw_checks\":" << input_minor_raw_checks
        << ",\"input_minor_raw_entries\":" << input_minor_raw_entries
        << ",\"input_minor_product_terms\":" << input_minor_product_terms
        << ",\"input_minor_old_input_terms\":" << input_minor_old_input_terms
        << ",\"input_minor_old_lift_terms\":" << input_minor_old_lift_terms
        << ",\"input_minor_old_gate_terms\":" << input_minor_old_gate_terms
        << ",\"input_minor_gather_entries\":" << input_minor_gather_entries
        << ",\"input_minor_accum_entries\":" << input_minor_accum_entries;
}
