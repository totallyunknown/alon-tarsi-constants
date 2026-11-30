// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Batch only requested pivot rows, grouped by identical target incidence.
// Requires Node/Row, dense(), pivot_coordinates() and the old grouped kernel.
static bool local_mix_mode = true, verify_local_mix = false;
static W pivot_mix_override_entries = 0;
static std::atomic<W> local_mix_comparisons{0}, local_mix_compared_entries{0}, pivot_mix_dense_terms{0},
    pivot_mix_scalar_terms{0}, pivot_mix_right_terms{0}, pivot_mix_old_right_terms{0},
    pivot_mix_image_peak{0}, pivot_mix_chunks{0}, pivot_mix_split_chunks{0}, pivot_mix_fallback_groups{0};
static void local_selected_mixed(int rid) {
    check();
    Row &r = rows[rid];
    Node &src = nodes[r.source];
    double begin = elapsed();
    if (src.d == 1) {
        local_gram(rid);
        return;
    }
    using Selection = std::unordered_map<Shape, std::vector<std::pair<int, int>>>;
    std::map<int, Selection> picks;
    std::unordered_map<Shape, bool> wanted;
    for (int tid : r.targets) {
        const Node &out = nodes[tid];
        auto &selection = picks[tid];
        for (int i = 0; i < out.q; i++) {
            int pivot = out.pivots[i];
            bool found = false;
            for (auto br : out.branches)
                if (br.off <= pivot && pivot < br.off + nodes[br.id].q) {
                    selection[nodes[br.id].nu].push_back({i, pivot - br.off});
                    wanted[nodes[br.id].nu] = true;
                    found = true;
                    break;
                }
            if (!found)
                throw std::runtime_error("mixed unresolved target pivot");
        }
    }
    struct Input {
        Branch source;
        const Block *lower;
    };
    std::map<int, std::vector<Input>> groups;
    for (auto sb : src.branches) {
        auto li = row_ids.find({sb.id, r.mask & ((1 << (src.d - 1)) - 1)});
        if (li == row_ids.end())
            continue;
        for (const auto &lower : rows[li->second].blocks)
            if (wanted.count(nodes[lower.target].nu))
                groups[lower.target].push_back({sb, &lower});
    }
    std::map<int, std::vector<U>> Z;
    W live = 0;
    auto output = [&](int tid) -> std::vector<U> & {
        auto it = Z.find(tid);
        if (it == Z.end()) {
            W size = W(nodes[tid].q) * src.q;
            if (live + size > entry_limit)
                throw std::runtime_error("mixed local accumulator budget");
            live += size;
            it = Z.emplace(tid, std::vector<U>(size)).first;
            peak_intermediate = std::max(peak_intermediate, live);
        }
        return it->second;
    };
    for (const auto &group : groups) {
        check();
        const auto &inputs = group.second;
        int b = inputs.size(), zid = group.first;
        const Node &zeta = nodes[zid];
        std::map<int, std::vector<U>> coefficients;
        std::vector<std::vector<int>> needed(b);
        for (int h = 0; h < b; h++) {
            const auto &in = inputs[h];
            const auto &eta = nodes[in.source.id];
            U ratio = embedding_ratio(src.nu, eta.nu, src.d);
            std::vector<bool> used(zeta.q, false);
            for (auto g : gate(src.nu, eta.nu, zeta.nu, src.d, 1)) {
                auto it = r.where.find(g.first);
                if (it == r.where.end() || !picks.at(it->second).count(zeta.nu))
                    continue;
                int tid = it->second;
                auto ci = coefficients.find(tid);
                if (ci == coefficients.end())
                    ci = coefficients.emplace(tid, std::vector<U>(b)).first;
                ci->second[h] = mul(ratio, g.second);
                for (auto pos : picks.at(tid).at(zeta.nu))
                    used[pos.second] = true;
            }
            for (int k = 0; k < zeta.q; k++)
                if (used[k])
                    needed[h].push_back(k);
            if (!needed[h].empty())
                pivot_mix_old_right_terms += W(zeta.q) * src.q * eta.q;
        }
        if (coefficients.empty())
            continue;
        struct Destination {
            int target, row;
        };
        std::vector<std::vector<Destination>> requests(zeta.q);
        for (const auto &c : coefficients) {
            output(c.first);
            for (auto pos : picks.at(c.first).at(zeta.nu))
                requests[pos.second].push_back({c.first, pos.first});
        }
        std::map<std::vector<int>, std::vector<int>> signatures;
        for (int k = 0; k < zeta.q; k++)
            if (!requests[k].empty()) {
                std::vector<int> ids;
                for (auto d : requests[k])
                    ids.push_back(d.target);
                signatures[ids].push_back(k);
            }
        // Limit retained forward images; 31-bit BLAS needs three conversion products.
        const W image_limit =
            pivot_mix_override_entries ? pivot_mix_override_entries : (P < 65536 ? 8000000 : 2000000);
        bool fallback = false;
        for (const auto &need : needed)
            if (W(need.size()) * src.q > image_limit)
                fallback = true;
        if (fallback) {
            pivot_mix_fallback_groups++;
            for (int h = 0; h < b; h++)
                if (!needed[h].empty()) {
                    const auto &in = inputs[h];
                    const auto &eta = nodes[in.source.id];
                    auto Y = dense(in.lower->A.data(), src.X.data() + W(in.source.off) * src.q, zeta.q, src.q,
                                   eta.q);
                    right_updates += W(zeta.q) * src.q * eta.q;
                    pivot_mix_right_terms += W(zeta.q) * src.q * eta.q;
                    for (const auto &c : coefficients)
                        if (U f = c.second[h]) {
                            auto &out = output(c.first);
                            for (auto pos : picks.at(c.first).at(zeta.nu))
                                for (int j = 0; j < src.q; j++) {
                                    W to = W(pos.first) * src.q + j;
                                    out[to] = plus(out[to], mul(f, Y[W(pos.second) * src.q + j]));
                                    scalar_updates++;
                                    pivot_mix_scalar_terms++;
                                }
                        }
                }
            continue;
        }
        for (int start = 0; start < b;) {
            int stop = start;
            W entries = 0;
            while (stop < b && entries + W(needed[stop].size()) * src.q <= image_limit) {
                entries += W(needed[stop].size()) * src.q;
                stop++;
            }
            if (stop == start)
                throw std::runtime_error("mixed local single-image admission");
            W previous = pivot_mix_image_peak.load();
            while (previous < entries && !pivot_mix_image_peak.compare_exchange_weak(previous, entries)) {
            }
            pivot_mix_chunks++;
            if (stop < b)
                pivot_mix_split_chunks++;
            struct Image {
                std::vector<U> value;
                std::vector<int> position;
            };
            std::vector<Image> images(stop - start);
            for (int h = start; h < stop; h++)
                if (!needed[h].empty()) {
                    const auto &in = inputs[h];
                    const auto &eta = nodes[in.source.id];
                    auto &image = images[h - start];
                    image.position.assign(zeta.q, -1);
                    int k = needed[h].size();
                    for (int i = 0; i < k; i++)
                        image.position[needed[h][i]] = i;
                    std::vector<U> packed;
                    const U *A = in.lower->A.data();
                    if (k != zeta.q) {
                        packed.resize(W(k) * eta.q);
                        for (int i = 0; i < k; i++)
                            std::copy_n(A + W(needed[h][i]) * eta.q, eta.q, packed.begin() + W(i) * eta.q);
                        A = packed.data();
                    }
                    image.value = dense(A, src.X.data() + W(in.source.off) * src.q, k, src.q, eta.q);
                    right_updates += W(k) * src.q * eta.q;
                    pivot_mix_right_terms += W(k) * src.q * eta.q;
                }
            for (const auto &signature : signatures) {
                const auto &targets = signature.first;
                const auto &indices = signature.second;
                std::vector<int> parents, active_targets;
                for (int h = start; h < stop; h++) {
                    bool used = false;
                    for (int t : targets)
                        used |= coefficients.at(t)[h] != 0;
                    if (used)
                        parents.push_back(h);
                }
                if (parents.empty())
                    continue;
                for (int i = 0; i < int(targets.size()); i++) {
                    bool used = false;
                    for (int h : parents)
                        used |= coefficients.at(targets[i])[h] != 0;
                    if (used)
                        active_targets.push_back(i);
                }
                int m = active_targets.size(), k = parents.size(), width = indices.size() * src.q;
                if (W(m) * k * width < 10000) {
                    for (int ti : active_targets) {
                        int tid = targets[ti];
                        auto &out = output(tid);
                        for (int h : parents)
                            if (U f = coefficients.at(tid)[h]) {
                                const auto &image = images[h - start];
                                for (int index : indices) {
                                    int from = image.position[index];
                                    if (from < 0)
                                        throw std::runtime_error("missing requested local image");
                                    int to = requests[index][ti].row;
                                    for (int j = 0; j < src.q; j++)
                                        out[W(to) * src.q + j] = plus(
                                            out[W(to) * src.q + j], mul(f, image.value[W(from) * src.q + j]));
                                    scalar_updates += src.q;
                                    pivot_mix_scalar_terms += src.q;
                                }
                            }
                    }
                } else {
                    std::vector<U> A(W(m) * k), B(W(k) * width);
                    for (int i = 0; i < m; i++)
                        for (int h = 0; h < k; h++)
                            A[W(i) * k + h] = coefficients.at(targets[active_targets[i]])[parents[h]];
                    for (int h = 0; h < k; h++) {
                        const auto &image = images[parents[h] - start];
                        for (int j = 0; j < int(indices.size()); j++) {
                            int from = image.position[indices[j]];
                            if (from < 0)
                                throw std::runtime_error("missing batched local image");
                            std::copy_n(image.value.begin() + W(from) * src.q, src.q,
                                        B.begin() + W(h) * width + W(j) * src.q);
                        }
                    }
                    auto mixed = dense(A.data(), B.data(), m, width, k);
                    pivot_mix_dense_terms += W(m) * width * k;
                    for (int i = 0; i < m; i++) {
                        int ti = active_targets[i];
                        auto &out = output(targets[ti]);
                        for (int j = 0; j < int(indices.size()); j++) {
                            int to = requests[indices[j]][ti].row;
                            for (int c = 0; c < src.q; c++)
                                out[W(to) * src.q + c] =
                                    plus(out[W(to) * src.q + c], mixed[W(i) * width + W(j) * src.q + c]);
                        }
                    }
                }
            }
            start = stop;
        }
    }
    for (auto &item : Z) {
        const Node &out = nodes[item.first];
        auto value = pivot_coordinates(out, std::move(item.second), src.q);
        bool nonzero = false;
        for (U x : value)
            nonzero |= x != 0;
        if (!nonzero)
            continue;
        if (local_entries + value.size() > entry_limit)
            throw std::runtime_error("mixed local matrix budget");
        local_entries += value.size();
        r.blocks.push_back({item.first, std::move(value)});
    }
    r.seconds = elapsed() - begin;
}
