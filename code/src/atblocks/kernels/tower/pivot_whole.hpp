// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Folded whole operator evaluated only on canonical pivot rows.
// Supplies invariant-image reconstruction. Input branches are retained:
// selecting output rows must not delete paths contributing through other inputs.
static bool pivot_whole = true, verify_pivot_whole = false;
static std::atomic<W> pivot_whole_jobs{0}, pivot_whole_output_rows{0}, pivot_whole_ambient_rows{0};
static std::atomic<W> pivot_whole_checks{0}, pivot_whole_entries{0};
static std::atomic<W> pivot_whole_lift_before{0}, pivot_whole_lift_after{0};
static std::atomic<W> pivot_whole_gate_before{0}, pivot_whole_gate_after{0};
static std::atomic<W> pivot_whole_groups_skipped{0};
static Matrix folded_pivot_rows(int id, bool hole, const Matrix &Y) {
    check();
    const Node &source = nodes[id];
    int d = source.d;
    if (Y.r != source.D || source.pivots.size() != size_t(source.q))
        throw std::runtime_error("pivot whole input shape");
    // Each entry is (local row, position in the original pivot selection).
    std::vector<std::vector<std::pair<int, int>>> selected(source.branches.size());
    std::vector<bool> seen(source.D, false);
    for (int i = 0; i < source.q; i++) {
        int p = source.pivots[i];
        if (p < 0 || p >= source.D || seen[p])
            throw std::runtime_error("pivot whole row selection");
        seen[p] = true;
        bool found = false;
        for (int bi = 0; bi < int(source.branches.size()); bi++) {
            auto br = source.branches[bi];
            if (p >= br.off && p < br.off + nodes[br.id].q) {
                selected[bi].push_back({p - br.off, i});
                found = true;
                break;
            }
        }
        if (!found)
            throw std::runtime_error("pivot whole branch selection");
    }
    std::map<int, std::vector<std::pair<int, int>>> groups;
    for (int bi = 0; bi < int(source.branches.size()); bi++) {
        int cid = source.branches[bi].id, rid = row_ids.at({cid, (1 << (d - 1)) - 1});
        for (const auto &block : rows[rid].blocks)
            groups[block.target].push_back({bi, rid});
    }
    Matrix answer(source.q, Y.c);
    for (const auto &group : groups) {
        check();
        int zid = group.first;
        const Node &zeta = nodes[zid];
        const auto &parents = group.second;
        std::vector<int> live, output_index(source.branches.size(), -1);
        W old_lift = 0, new_lift = 0;
        for (int j = 0; j < int(parents.size()); j++) {
            int bi = parents[j].first;
            old_lift += W(nodes[source.branches[bi].id].q) * Y.c * zeta.q;
            if (!selected[bi].empty()) {
                output_index[bi] = live.size();
                live.push_back(j);
                new_lift += W(selected[bi].size()) * Y.c * zeta.q;
            }
        }
        pivot_whole_lift_before += old_lift;
        pivot_whole_lift_after += new_lift;
        pivot_whole_gate_before += W(parents.size()) * parents.size() * zeta.q * Y.c;
        pivot_whole_gate_after += W(live.size()) * parents.size() * zeta.q * Y.c;
        if (live.empty()) {
            pivot_whole_groups_skipped++;
            continue;
        }
        Matrix images(parents.size(), zeta.q * Y.c);
        std::vector<U> mix(W(live.size()) * parents.size());
        for (int i = 0; i < int(parents.size()); i++) {
            auto br = source.branches[parents[i].first];
            const Node &eta = nodes[br.id];
            const Matrix &K = composed(parents[i].second, zid, hole);
            auto V = dense(K.v.data(), Y.v.data() + W(br.off) * Y.c, zeta.q, Y.c, eta.q);
            folded_dense_terms += W(zeta.q) * Y.c * eta.q;
            std::copy(V.begin(), V.end(), images.v.begin() + W(i) * images.c);
            U ratio = embedding_ratio(source.nu, eta.nu, d);
            for (auto g : gate(source.nu, eta.nu, zeta.nu, d, hole ? 0 : 1)) {
                auto it = source.where.find(g.first);
                if (it == source.where.end())
                    continue;
                int j = output_index[it->second];
                if (j >= 0)
                    mix[W(j) * parents.size() + i] = mul(ratio, g.second);
            }
        }
        Matrix all_mixed;
        if (dense_gate_mix && W(live.size()) * parents.size() * images.c >= 10000) {
            all_mixed = Matrix(live.size(), images.c);
            int tile = std::max(1, std::min(images.c, 1000000 / std::max(1, images.r)));
            for (int start = 0; start < images.c; start += tile) {
                int nc = std::min(tile, images.c - start);
                Matrix B(images.r, nc);
                for (int i = 0; i < images.r; i++)
                    std::copy_n(images.v.begin() + W(i) * images.c + start, nc, B.v.begin() + W(i) * nc);
                auto value = dense(mix.data(), B.v.data(), all_mixed.r, nc, images.r);
                for (int j = 0; j < all_mixed.r; j++)
                    std::copy_n(value.begin() + W(j) * nc, nc, all_mixed.v.begin() + W(j) * images.c + start);
                gate_dense_terms += W(all_mixed.r) * images.r * nc;
            }
        }
        if (verify_whole_mix && all_mixed.r) {
            for (int j = 0; j < all_mixed.r; j++)
                for (int k = 0; k < images.c; k++) {
                    U want = 0;
                    for (int i = 0; i < images.r; i++)
                        want = plus(want, mul(mix[W(j) * images.r + i], images.v[W(i) * images.c + k]));
                    if (want != all_mixed.v[W(j) * images.c + k])
                        throw std::runtime_error("pivot whole rectangular mix versus scalar reference");
                }
            whole_mix_comparisons++;
            whole_mix_entries += all_mixed.v.size();
        }
        for (int j = 0; j < int(live.size()); j++) {
            int parent = live[j], bi = parents[parent].first;
            auto br = source.branches[bi];
            const Node &lam = nodes[br.id];
            const auto &chosen = selected[bi];
            int nq = chosen.size();
            Matrix mixed(zeta.q, Y.c);
            if (all_mixed.r)
                std::copy_n(all_mixed.v.begin() + W(j) * all_mixed.c, mixed.v.size(), mixed.v.begin());
            else
                for (int i = 0; i < int(parents.size()); i++) {
                    U factor = mix[W(j) * parents.size() + i];
                    if (!factor)
                        continue;
                    for (W k = 0; k < mixed.v.size(); k++)
                        mixed.v[k] = plus(mixed.v[k], mul(factor, images.v[W(i) * images.c + k]));
                    folded_scalar_updates += mixed.v.size();
                }
            for (int i = 0; i < zeta.q; i++)
                for (int k = 0; k < Y.c; k++)
                    mixed.v[W(i) * Y.c + k] = mul(mixed.v[W(i) * Y.c + k], zeta.norms[i]);
            const Block *L = row_block(parents[parent].second, zid);
            if (!L)
                throw std::runtime_error("missing pivot whole local block");
            Matrix columns(zeta.q, nq);
            for (int i = 0; i < zeta.q; i++)
                for (int k = 0; k < nq; k++)
                    columns.v[W(i) * nq + k] = L->A[W(i) * lam.q + chosen[k].first];
            auto out = dense(columns.v.data(), mixed.v.data(), nq, Y.c, zeta.q, true);
            folded_dense_terms += W(nq) * Y.c * zeta.q;
            U scale = mul(context_scale(source.nu, lam.nu, d, d),
                          mul(context_scale(lam.nu, zeta.nu, d, d - 1), norm_factor(lam.nu, zeta.nu, d)));
            for (int i = 0; i < nq; i++) {
                U factor = mul(scale, lam.inorms[chosen[i].first]);
                for (int k = 0; k < Y.c; k++) {
                    W to = W(chosen[i].second) * Y.c + k;
                    answer.v[to] = plus(answer.v[to], mul(factor, out[W(i) * Y.c + k]));
                }
            }
        }
    }
    pivot_whole_jobs++;
    pivot_whole_output_rows += source.q;
    pivot_whole_ambient_rows += source.D;
    return answer;
}
static void pivot_whole_config() {
    if (const char *p = std::getenv("AT_JACKSON_PIVOT_WHOLE")) {
        int value = std::stoi(p);
        if (value < 0 || value > 1)
            throw std::runtime_error("pivot whole configuration");
        pivot_whole = value;
    }
    verify_pivot_whole = std::getenv("AT_JACKSON_VERIFY_PIVOT_WHOLE") != nullptr;
    if (verify_pivot_whole && !pivot_whole)
        throw std::runtime_error("pivot whole verification needs selected rows");
}
static void pivot_whole_output(std::ostream &out) {
    out << ",\"pivot_whole\":" << (pivot_whole ? "true" : "false")
        << ",\"pivot_whole_jobs\":" << pivot_whole_jobs
        << ",\"pivot_whole_output_rows\":" << pivot_whole_output_rows
        << ",\"pivot_whole_ambient_rows\":" << pivot_whole_ambient_rows
        << ",\"pivot_whole_checks\":" << pivot_whole_checks
        << ",\"pivot_whole_entries\":" << pivot_whole_entries
        << ",\"pivot_whole_lift_before\":" << pivot_whole_lift_before
        << ",\"pivot_whole_lift_after\":" << pivot_whole_lift_after
        << ",\"pivot_whole_gate_before\":" << pivot_whole_gate_before
        << ",\"pivot_whole_gate_after\":" << pivot_whole_gate_after
        << ",\"pivot_whole_groups_skipped\":" << pivot_whole_groups_skipped;
}
