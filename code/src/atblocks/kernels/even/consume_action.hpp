// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
static std::map<int, Matrix> early_action_apply(int rid, const Matrix &input) {
    const Row &r = rows[rid];
    const Node &src = nodes[r.source];
    int width = input.c;
    if (input.r != src.D || width <= 0)
        throw std::runtime_error("early action input shape");
    if (src.d == 1) {
        Matrix a(1, width);
        a.v = input.v;
        return {{r.targets.at(0), std::move(a)}};
    }
    using Selection = std::unordered_map<Shape, std::vector<std::pair<int, int>>>;
    std::map<int, Selection> picks;
    std::unordered_map<Shape, bool> wanted;
    for (int tid : r.targets) {
        const Node &out = nodes[tid];
        for (int i = 0; i < out.q; i++) {
            int pivot = target_output_pivots(tid).at(i);
            bool found = false;
            for (auto br : out.branches)
                if (br.off <= pivot && pivot < br.off + nodes[br.id].q) {
                    picks[tid][nodes[br.id].nu].push_back({i, pivot - br.off});
                    wanted[nodes[br.id].nu] = true;
                    found = true;
                    break;
                }
            if (!found)
                throw std::runtime_error("early action target pivot");
        }
    }
    std::map<int, Matrix> Z;
    for (auto sb : src.branches) {
        const Node &eta = nodes[sb.id];
        U ratio = embedding_ratio(src.nu, eta.nu, src.d);
        auto li = row_ids.find({sb.id, r.mask & ((1 << (src.d - 1)) - 1)});
        if (li == row_ids.end())
            continue;
        for (const auto &lower : rows[li->second].blocks) {
            check();
            const Node &zeta = nodes[lower.target];
            if (!wanted.count(zeta.nu))
                continue;
            std::vector<std::pair<int, U>> choices;
            for (auto g : gate(src.nu, eta.nu, zeta.nu, src.d, 1)) {
                auto it = r.where.find(g.first);
                if (it != r.where.end() && picks.at(it->second).count(zeta.nu))
                    choices.push_back({it->second, g.second});
            }
            if (choices.empty())
                continue;
            if (lower.A.size() != W(zeta.q) * eta.q)
                throw std::runtime_error("compact lower row read after retirement");
            auto Y = dense(lower.A.data(), input.v.data() + W(sb.off) * width, zeta.q, width, eta.q);
            early_action_terms += W(zeta.q) * width * eta.q;
            early_canonical_full_terms += W(zeta.q) * src.q * eta.q;
            for (auto choice : choices) {
                auto it = Z.find(choice.first);
                if (it == Z.end())
                    it = Z.emplace(choice.first, Matrix(nodes[choice.first].q, width)).first;
                U factor = mul(ratio, choice.second);
                auto &acc = it->second;
                for (auto pos : picks.at(choice.first).at(zeta.nu))
                    for (int j = 0; j < width; j++) {
                        W at = W(pos.first) * width + j;
                        acc.v[at] = plus(acc.v[at], mul(factor, Y[W(pos.second) * width + j]));
                    }
            }
        }
    }
    for (auto &item : Z) {
        if (target_minor_active[item.first])
            continue;
        W before = left_updates;
        item.second.v = pivot_coordinates(nodes[item.first], std::move(item.second.v), width);
        early_solve_terms += left_updates - before;
    }
    return Z;
}
