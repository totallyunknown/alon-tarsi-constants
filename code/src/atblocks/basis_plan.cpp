// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Inventory of recursive invariant-basis nodes (see basis_plan.h).
#include "atblocks/basis_plan.h"

namespace atblocks {
int BasisPlan::add(const Part &nu, const Content &content) {
    auto key = std::make_pair(nu, content);
    auto it = ids.find(key);
    if (it != ids.end())
        return it->second;
    int64_t q = mult.get(nu, content);
    if (!q)
        throw std::runtime_error("atblocks plan: basis node of rank 0 " + partitionText(nu));
    std::vector<int> children;
    if (content.size() > 1) {
        Content prevContent(content.begin(), content.end() - 1);
        const auto &prev = mult.of(prevContent);
        for (const Part &mu : plethysm::pieriPredecessors(nu, content.back())) {
            auto pit = prev.find(mu);
            if (mu.size() < content.size() && pit != prev.end() && pit->second)
                children.push_back(add(mu, prevContent));
        }
    }
    int64_t D = 1;
    if (!children.empty()) {
        D = 0;
        for (int c : children)
            D += nodes[c].q;
    }
    int idx = (int)nodes.size();
    ids[key] = idx;
    BasisNode node;
    node.nu = nu;
    node.content = content;
    node.q = q;
    node.ambient = D;
    node.children = children;
    nodes.push_back(node);
    return idx;
}

BasisInventory basisTarget(int n, bool allLocal) {
    double t0 = nowSeconds();
    int a = n / 2, b = (n + 1) / 2, m = n % 2 ? n - 1 : n;
    BasisPlan plan(m);
    std::set<int> roots;
    std::vector<Part> nuRoots;
    for (auto &t : blockTypes(a, b, m))
        nuRoots.push_back(t.nu);
    auto family = [&](const std::vector<Part> &start, int steps, int strip,
                      const std::function<Content(int)> &content) {
        std::set<Part> active(start.begin(), start.end());
        for (int k = 0; k <= (allLocal ? steps : 0); k++) {
            Content c = content(k);
            for (auto &nu : active)
                roots.insert(plan.add(nu, c));
            if (k == steps || !allLocal)
                break;
            auto future = plethysm::expand(steps - k - 1, strip, (int)c.size(), m);
            const auto &q = plan.mult.of(content(k + 1));
            std::set<Part> next;
            for (auto &nu : active)
                for (const Part &lam : plethysm::pieriPredecessors(nu, strip)) {
                    auto qi = q.find(lam);
                    auto fi = future.find(lam);
                    if (qi != q.end() && qi->second && fi != future.end() && fi->second)
                        next.insert(lam);
                }
            active = next;
        }
    };
    family(nuRoots, a, b, [&](int k) { return Content(b, a - k); });
    if (a != b) {
        family(nuRoots, b, a, [&](int k) { return Content(a, b - k); });
        for (int d : {a, b}) {
            std::vector<Part> comp;
            for (auto &nu : nuRoots)
                comp.push_back(boxComplement(nu, d, m));
            family(comp, d, d - 1, [d](int k) {
                Content c(k, d - k);
                c.resize(d, d - k - 1);
                return c;
            });
        }
    }
    BasisInventory inv;
    inv.n = n;
    inv.allLocal = allLocal;
    inv.nodes = plan.nodes.size();
    inv.roots = roots.size();
    for (auto &x : plan.nodes) {
        int64_t entries = x.q * x.ambient;
        inv.basisEntries += entries;
        inv.largestBasisEntries = std::max(inv.largestBasisEntries, entries);
        inv.largestAmbient = std::max(inv.largestAmbient, x.ambient);
        inv.largestRank = std::max(inv.largestRank, x.q);
        int g = 1;
        for (int i = (int)x.content.size() - 2; i >= 0 && x.content[i] == x.content.back(); i--)
            g++;
        if (g > 1) {
            inv.orthogonalizationUpdates += x.ambient * x.q * (x.q - 1) / 2;
            inv.diagonalUpdates += entries;
        }
    }
    inv.seconds = nowSeconds() - t0;
    return inv;
}
}  // namespace atblocks
