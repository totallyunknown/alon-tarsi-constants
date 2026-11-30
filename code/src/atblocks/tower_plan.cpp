// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Folded uniform tower of the optimized kernels (see tower_plan.h). The numbering follows the insertion order
// of the original planner, so that exported plans agree with the archived ones.
#include "atblocks/tower_plan.h"
#include "core/combinatorics.h"
#include <unordered_set>

namespace atblocks {
namespace {
// RowPlan.add: a local row with all its lower rows, unfiltered
struct RowPlan {
    BasisPlan basis;
    std::vector<TowerRow> rows;
    std::map<std::tuple<Part, Content, Content>, int> ids;
    explicit RowPlan(int width) : basis(width) {}
    int add(const Part &nu, const Content &c, const Content &delta) {
        auto key = std::make_tuple(nu, c, delta);
        auto it = ids.find(key);
        if (it != ids.end())
            return it->second;
        int strip = 0;
        for (size_t i = 0; i < c.size(); i++) {
            if ((delta[i] != 0 && delta[i] != 1) || delta[i] > c[i])
                throw std::runtime_error("atblocks tower: invalid row decrement");
            strip += delta[i];
        }
        int source = basis.add(nu, c);
        std::vector<int> nodeChildren = basis.nodes[source].children, children;
        Content c1(c.begin(), c.end() - 1), d1(delta.begin(), delta.end() - 1);
        for (int i : nodeChildren) {
            Part child = basis.nodes[i].nu;
            children.push_back(add(child, c1, d1));
        }
        Content target(c.size());
        for (size_t i = 0; i < c.size(); i++)
            target[i] = c[i] - delta[i];
        const auto &dims = basis.mult.of(target);
        std::vector<int> targets;
        for (const Part &lam : plethysm::pieriPredecessors(nu, strip)) {
            auto d = dims.find(lam);
            if (lam.size() <= c.size() && d != dims.end() && d->second)
                targets.push_back(basis.add(lam, target));
        }
        int idx = (int)rows.size();
        ids[key] = idx;
        TowerRow r;
        r.source = source;
        for (size_t i = 0; i < delta.size(); i++)
            r.mask |= delta[i] << i;
        r.children = children;
        r.targets = targets;
        rows.push_back(r);
        return idx;
    }
};

// Plan
struct Tower {
    int n, m, a, b;
    RowPlan rp;
    TowerPlan out;
    explicit Tower(int n_) : n(n_), m(n_ - n_ % 2), a(n_ / 2), b((n_ + 1) / 2), rp(n_ - n_ % 2) {}
    void fullBasis(int node) {
        if (!out.full.insert(node).second)
            return;
        std::vector<int> children = rp.basis.nodes[node].children;
        for (int c : children)
            fullBasis(c);
    }
    int whole(const Part &nu, int d, bool hole) {
        return wholeId(rp.basis.add(nu, Content(d, d - (int)hole)), d, hole);
    }
    // the same with the node already known (its content is (d - hole)^d); avoids the key lookups in the inner
    // loop of fold, which dominated the run time of the n = 16 tower
    int wholeId(int node, int d, bool hole) {
        const Content &c = rp.basis.nodes[node].content;
        if ((int)c.size() != d || c[0] != d - (int)hole)
            throw std::runtime_error("atblocks tower: whole operator on a node of the wrong content");
        if (!out.wholes.insert({node, hole}).second)
            return node;
        fullBasis(node);
        if (d > 1)
            foldId(node, d, hole);
        return node;
    }
    int fold(const Part &nu, int d, bool hole) {
        return foldId(rp.basis.add(nu, Content(d, d - (int)hole)), d, hole);
    }
    int foldId(int node, int d, bool hole) {
        int t = d - (int)hole;
        if (out.folds.count({node, hole}))
            return node;
        std::vector<int> children = rp.basis.nodes[node].children, rids;
        for (int child : children) {
            fullBasis(child);
            // the row removing one box from each colour of the child (content (t)^(d-1)) depends on the child
            // only; looked up once per child instead of by its (shape, content, decrement) key
            auto cr = childRow.find(child);
            int rid;
            if (cr != childRow.end())
                rid = cr->second;
            else {
                Part eta = rp.basis.nodes[child].nu;  // a copy: rp.add may grow the node vector
                rid = rp.add(eta, Content(d - 1, t), Content(d - 1, 1));
                childRow[child] = rid;
            }
            rids.push_back(rid);
            // a row shared by many folds: once its targets are all unfolded (whole operators exist and the
            // composed blocks are recorded), a later visit with the same hole flag changes nothing
            if (rowDone[hole].count(rid))
                continue;
            std::vector<int> targets = rp.rows[rid].targets;
            for (int target : targets) {
                wholeId(target, d - 1, hole);
                out.composed.insert(std::make_tuple(rid, target, hole));
            }
            rowDone[hole].insert(rid);
        }
        out.folds[{node, hole}] = rids;
        return node;
    }
    std::unordered_map<int, int> childRow;
    std::unordered_set<int> rowDone[2];
    void build() {
        bool odd = n % 2;
        for (auto &t : blockTypes(a, b, m)) {
            const Part &nu = t.nu;
            int left = rp.basis.add(nu, Content(a, b)), right = rp.basis.add(nu, Content(b, a));
            int dl = rp.basis.add(boxComplement(nu, a, m), Content(a, a - n % 2));
            int dr = rp.basis.add(boxComplement(nu, b, m), Content(b, b - n % 2));
            if (odd) {
                fullBasis(left);
                whole(rp.basis.nodes[dl].nu, a, true);
                fold(rp.basis.nodes[dr].nu, b, true);
                int rid = rp.add(nu, Content(a, b), Content(a, 1));
                std::vector<int> targets = rp.rows[rid].targets;
                for (int target : targets) {
                    whole(rp.basis.nodes[target].nu, a, false);
                    out.composed.insert(std::make_tuple(rid, target, false));
                }
            } else {
                fold(nu, a, false);
                fold(rp.basis.nodes[dl].nu, a, false);
            }
            out.end.push_back({nu, endWeight(nu, m), left, right, dl, dr, true});
        }
        for (size_t r = 0; r < rp.rows.size(); r++) {
            fullBasis(rp.rows[r].source);
            std::vector<int> targets = rp.rows[r].targets;
            for (int t : targets)
                fullBasis(t);
        }
        for (auto &x : rp.basis.nodes)
            for (int c : x.content)
                if (c != x.content[0])
                    throw std::runtime_error("atblocks tower: nonuniform content");
        out.n = n;
        out.nodes = rp.basis.nodes;
        out.rows = rp.rows;
    }
};

// Restricted_plan: the dependency closure of the Jackson end types in the full tower. Dense flags
// instead of sets; a row is unfolded once per hole flag (its targets and composed blocks depend only on the
// row and the flag), which removes the repeated walks over rows shared by many folds (n = 16: 10 s -> 0.2 s).
struct JacksonClosure {
    const TowerPlan &old;
    std::vector<char> keptNode, full, keptRow, whole_[2], folded[2], rowDone[2];
    std::vector<std::vector<int>> foldRows[2];
    std::unordered_map<uint64_t, int> rowIds;  // (source, mask) -> row
    explicit JacksonClosure(const TowerPlan &p) : old(p) {
        size_t N = p.nodes.size(), R = p.rows.size();
        keptNode.assign(N, 0);
        full.assign(N, 0);
        keptRow.assign(R, 0);
        for (int h = 0; h < 2; h++) {
            whole_[h].assign(N, 0);
            folded[h].assign(N, 0);
            rowDone[h].assign(R, 0);
            foldRows[h].assign(N, {});
        }
        for (size_t i = 0; i < R; i++)
            rowIds[(uint64_t)p.rows[i].source << 32 | (uint32_t)p.rows[i].mask] = (int)i;
    }
    void node(int i, bool makeFull) {
        keptNode[i] = 1;
        if (makeFull) {
            if (full[i])
                return;
            full[i] = 1;
        }
        for (int c : old.nodes[i].children)
            node(c, true);
    }
    void row(int i) {
        if (keptRow[i])
            return;
        keptRow[i] = 1;
        const TowerRow &r = old.rows[i];
        node(r.source, true);
        for (int t : r.targets)
            node(t, true);
        for (int c : r.children)
            row(c);
    }
    void whole(int i, bool hole) {
        if (whole_[hole][i])
            return;
        whole_[hole][i] = 1;
        node(i, true);
        if (old.nodes[i].content.size() > 1)
            fold(i, hole);
    }
    void fold(int i, bool hole) {
        if (folded[hole][i])
            return;
        folded[hole][i] = 1;
        node(i, false);
        for (int child : old.nodes[i].children) {
            uint64_t mask = (1u << old.nodes[child].content.size()) - 1;
            auto it = rowIds.find((uint64_t)child << 32 | mask);
            if (it == rowIds.end())
                throw std::runtime_error("atblocks: Jackson fold without its local row");
            int rid = it->second;
            row(rid);
            foldRows[hole][i].push_back(rid);
            if (rowDone[hole][rid])
                continue;
            rowDone[hole][rid] = 1;
            for (int t : old.rows[rid].targets)
                whole(t, hole);
        }
    }
};

// renumbering of a kept subset (sorted old ids -> new ids)
std::map<int, int> renumber(const std::set<int> &kept) {
    std::map<int, int> m;
    int k = 0;
    for (int i : kept)
        m[i] = k++;
    return m;
}

void copyKept(const TowerPlan &p, const std::set<int> &nodes, const std::set<int> &rows, TowerPlan &out,
              std::map<int, int> &ni, std::map<int, int> &ri) {
    ni = renumber(nodes);
    ri = renumber(rows);
    for (int i : nodes) {
        BasisNode x = p.nodes[i];
        for (int &c : x.children)
            c = ni.at(c);
        out.nodes.push_back(x);
    }
    for (int i : rows) {
        TowerRow r = p.rows[i];
        r.source = ni.at(r.source);
        for (int &t : r.targets)
            t = ni.at(t);
        for (int &c : r.children)
            c = ri.at(c);
        out.rows.push_back(r);
    }
}
}  // namespace

TowerPlan fullTower(int n) {
    if (n < 3 || n > 16)
        throw std::runtime_error("atblocks tower: order 3..16");
    double t0 = nowSeconds();
    Tower t(n);
    t.build();
    t.out.seconds = nowSeconds() - t0;
    return t.out;
}

TowerPlan restrictedPlan(const TowerPlan &old) {
    int n = old.n, d = n / 2;
    if (n % 2)
        throw std::runtime_error("atblocks: the Jackson restriction needs even n");
    std::set<Part> support, endpoints;
    {
        for (auto &t : blockTypes(d, d, n - 1))
            support.insert(t.nu);
    }
    endpoints = support;
    for (auto &nu : support)
        endpoints.insert(boxComplement(nu, d, n));
    TowerPlan out;
    out.n = n;
    out.jackson = true;
    double t0 = nowSeconds();
    std::set<Part> seen;
    for (auto &e : old.end)
        if (endpoints.count(e.nu)) {
            TowerEnd x = e;
            bool in = support.count(e.nu) > 0;
            x.weight = in ? endWeight(e.nu, n - 1) : mpz_class(0);
            x.contributes = in;
            out.end.push_back(x);
            seen.insert(e.nu);
        }
    if (seen != endpoints)
        throw std::runtime_error("atblocks: Jackson endpoints missing from the full tower");
    JacksonClosure c(old);
    {
        for (auto &e : out.end) {
            c.fold(e.left, false);
            c.fold(e.dualLeft, false);
        }
    }
    std::set<int> keptNodes, keptRows;
    for (size_t i = 0; i < old.nodes.size(); i++)
        if (c.keptNode[i])
            keptNodes.insert((int)i);
    for (size_t i = 0; i < old.rows.size(); i++)
        if (c.keptRow[i])
            keptRows.insert((int)i);
    std::map<int, int> ni, ri;
    copyKept(old, keptNodes, keptRows, out, ni, ri);
    for (auto &e : out.end) {
        e.left = ni.at(e.left);
        e.right = ni.at(e.right);
        e.dualLeft = ni.at(e.dualLeft);
        e.dualRight = ni.at(e.dualRight);
    }
    for (size_t i = 0; i < old.nodes.size(); i++) {
        if (c.full[i])
            out.full.insert(ni.at((int)i));
        for (int h = 0; h < 2; h++) {
            if (c.whole_[h][i])
                out.wholes.insert({ni.at((int)i), h == 1});
            if (c.folded[h][i]) {
                std::vector<int> rr;
                for (int r : c.foldRows[h][i])
                    rr.push_back(ri.at(r));
                out.folds[{ni.at((int)i), h == 1}] = rr;
            }
        }
    }
    for (int h = 0; h < 2; h++)
        for (size_t r = 0; r < old.rows.size(); r++)
            if (c.rowDone[h][r])
                for (int t : old.rows[r].targets)
                    out.composed.insert(std::make_tuple(ri.at((int)r), ni.at(t), h == 1));
    out.seconds = old.seconds + nowSeconds() - t0;
    return out;
}

TowerPlan oddSubset(const TowerPlan &p, const std::vector<int> &endIds) {
    if (p.n % 2 == 0 || endIds.empty())
        throw std::runtime_error("atblocks: odd subset needs odd n and end types");
    std::map<int, int> rowBySource;
    for (size_t i = 0; i < p.rows.size(); i++)
        if (!rowBySource.emplace(p.rows[i].source, (int)i).second)
            throw std::runtime_error("atblocks: two rows with one source in the odd tower");
    std::set<int> nodes, full, rows;
    std::set<std::pair<int, bool>> whole, folded;
    std::set<std::tuple<int, int, bool>> comp;
    std::function<void(int)> layout = [&](int i) {
        if (!nodes.insert(i).second)
            return;
        for (int c : p.nodes[i].children)
            layout(c);
    };
    std::function<void(int)> basis = [&](int i) {
        if (!full.insert(i).second)
            return;
        layout(i);
        for (int c : p.nodes[i].children)
            basis(c);
    };
    std::function<void(int)> row = [&](int i) {
        if (!rows.insert(i).second)
            return;
        const TowerRow &r = p.rows[i];
        basis(r.source);
        for (int t : r.targets)
            basis(t);
        for (int c : r.children)
            row(c);
    };
    std::function<void(int, bool)> wh;
    std::function<void(int, bool)> fold = [&](int i, bool h) {
        if (!folded.insert({i, h}).second)
            return;
        layout(i);
        for (int c : p.nodes[i].children)
            basis(c);
        for (int rid : p.folds.at({i, h})) {
            row(rid);
            for (int t : p.rows[rid].targets) {
                wh(t, h);
                comp.insert(std::make_tuple(rid, t, h));
            }
        }
    };
    wh = [&](int i, bool h) {
        if (!whole.insert({i, h}).second)
            return;
        basis(i);
        if (p.nodes[i].content.size() > 1)
            fold(i, h);
    };
    for (int eid : endIds) {
        const TowerEnd &e = p.end.at((size_t)eid);
        basis(e.left);
        layout(e.right);
        wh(e.dualLeft, true);
        fold(e.dualRight, true);
        int rid = rowBySource.at(e.left);
        row(rid);
        for (int t : p.rows[rid].targets) {
            wh(t, false);
            comp.insert(std::make_tuple(rid, t, false));
        }
    }
    for (int i : full)
        if (!p.full.count(i))
            throw std::runtime_error("atblocks: odd subset outside the admitted tower");
    TowerPlan out;
    out.n = p.n;
    std::map<int, int> ni, ri;
    copyKept(p, nodes, rows, out, ni, ri);
    for (int i : full)
        out.full.insert(ni.at(i));
    for (int eid : endIds) {
        TowerEnd e = p.end[(size_t)eid];
        e.left = ni.at(e.left);
        e.right = ni.at(e.right);
        e.dualLeft = ni.at(e.dualLeft);
        e.dualRight = ni.at(e.dualRight);
        out.end.push_back(e);
    }
    for (auto &w : whole)
        out.wholes.insert({ni.at(w.first), w.second});
    for (auto &c : comp)
        out.composed.insert(std::make_tuple(ri.at(std::get<0>(c)), ni.at(std::get<1>(c)), std::get<2>(c)));
    for (auto &f : folded) {
        std::vector<int> rr;
        for (int r : p.folds.at(f))
            rr.push_back(ri.at(r));
        out.folds[{ni.at(f.first), f.second}] = rr;
    }
    return out;
}

std::string exportTower(const TowerPlan &p, int jacksonComponent) {
    std::ostringstream s;
    if (jacksonComponent >= 0)
        s << "ATBLOCKS_JACKSON_J_V1\n" << p.n << " " << p.n - 1 << " " << jacksonComponent << "\n";
    else
        s << "ATBLOCKS_SHAPE5_V1\n";
    s << p.nodes.size() << "\n";
    for (size_t i = 0; i < p.nodes.size(); i++) {
        const BasisNode &x = p.nodes[i];
        s << pack(x.nu, 5) << " " << x.content.size() << " " << x.q << " " << (p.full.count((int)i) ? 1 : 0);
        for (int c : x.content)
            s << " " << c;
        s << " " << x.children.size();
        for (int c : x.children)
            s << " " << c;
        s << "\n";
    }
    s << p.rows.size() << "\n";
    for (auto &r : p.rows) {
        s << r.source << " " << r.mask << " " << r.targets.size();
        for (int t : r.targets)
            s << " " << t;
        s << "\n";
    }
    s << p.wholes.size() << "\n";
    for (auto &w : p.wholes)
        s << w.first << " " << (w.second ? 1 : 0) << "\n";
    s << p.composed.size() << "\n";
    for (auto &c : p.composed)
        s << std::get<0>(c) << " " << std::get<1>(c) << " " << (std::get<2>(c) ? 1 : 0) << "\n";
    s << p.n << " " << p.end.size() << "\n";
    for (auto &e : p.end)
        s << pack(e.nu, 5) << " " << e.weight.get_str() << " " << e.left << " " << e.right << " "
          << e.dualLeft << " " << e.dualRight << "\n";
    return s.str();
}

TowerInventory towerInventory(const TowerPlan &p) {
    TowerInventory v;
    auto q = [&](int i) { return mpz_class((long)p.nodes[i].q); };
    for (int i : p.full) {
        v.basisEntries += q(i) * (long)p.nodes[i].ambient;
        auto &d = v.byDepth[(int)p.nodes[i].content.size()];
        d[0]++;
        d[1] += p.nodes[i].q * p.nodes[i].ambient;
        d[2] = std::max(d[2], p.nodes[i].q);
    }
    for (auto &r : p.rows)
        for (int t : r.targets)
            v.localEntries += q(r.source) * q(t);
    for (auto &w : p.wholes)
        v.wholeEntries += q(w.first) * q(w.first);
    for (auto &c : p.composed)
        v.composedEntries += q(p.rows[std::get<0>(c)].source) * q(std::get<1>(c));
    v.payloadBytes = 4 * (v.basisEntries + v.localEntries + v.wholeEntries + v.composedEntries);
    for (auto &e : p.end) {
        (e.contributes ? v.contributing : v.helpers)++;
        if (p.jackson && e.nu <= boxComplement(e.nu, p.n / 2, p.n)) {
            v.orbits++;
            v.maxOrbitRank = std::max(v.maxOrbitRank, p.nodes[e.left].q);
            v.orbitRankCubes += q(e.left) * q(e.left) * q(e.left);
        }
    }
    return v;
}

Catalogue towerCatalogue(const TowerPlan &p) {
    Catalogue c;
    for (auto &e : p.end) {
        if (e.weight != endWeightHookContent(e.nu, p.n - 1))
            throw std::runtime_error("atblocks: tower weights disagree with the hook-content formula");
        if (!c.emplace(e.nu, CatalogueEntry{e.weight, p.nodes[e.left].q, p.nodes[e.left].ambient}).second)
            throw std::runtime_error("atblocks: duplicate tower end type");
    }
    return c;
}
}  // namespace atblocks
