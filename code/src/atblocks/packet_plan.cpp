// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Packet plans of the atblocks runs for n = 15, 16 (see packet_plan.h).
#include "atblocks/packet_plan.h"
#include "core/combinatorics.h"
#include "core/sha256.h"

namespace atblocks {
namespace {
void require(bool ok, const std::string &what) {
    if (!ok)
        throw std::runtime_error("atblocks packets: " + what);
}
Part padTo(const Part &nu, size_t d) {
    Part p(nu);
    if (p.size() < d)
        p.resize(d, 0);
    return p;
}
Part strip(const Part &nu) {
    Part p;
    for (int x : nu)
        if (x)
            p.push_back(x);
    return p;
}

// The dependency closure of the Jackson restriction (restricted_plan) for given end types: both
// folds of every end type, each fold through the full local rows of the children of its node, every
// target of such a row as whole operator, recursively. Written without std::function: the closure of a
// large orbit visits some ten thousand nodes.
struct Closure {
    const TowerPlan &old;
    std::map<std::pair<int, int>, int> rowIds;  // (source, mask) -> row
    std::set<int> keptNodes, full, keptRows;
    std::set<std::pair<int, bool>> wholes;
    std::set<std::tuple<int, int, bool>> composed;
    std::map<std::pair<int, bool>, std::vector<int>> folds;
    explicit Closure(const TowerPlan &p) : old(p) {
        for (size_t i = 0; i < old.rows.size(); i++)
            rowIds[{old.rows[i].source, old.rows[i].mask}] = (int)i;
    }
    void node(int i, bool makeFull) {
        keptNodes.insert(i);
        if (makeFull && !full.insert(i).second)
            return;
        for (int c : old.nodes[i].children)
            node(c, true);
    }
    void row(int i) {
        if (!keptRows.insert(i).second)
            return;
        const TowerRow &r = old.rows[i];
        node(r.source, true);
        for (int t : r.targets)
            node(t, true);
        for (int c : r.children)
            row(c);
    }
    void whole(int i, bool hole) {
        if (!wholes.insert({i, hole}).second)
            return;
        node(i, true);
        if (old.nodes[i].content.size() > 1)
            fold(i, hole);
    }
    void fold(int i, bool hole) {
        if (folds.count({i, hole}))
            return;
        node(i, false);
        std::vector<int> &rr = folds[{i, hole}];
        for (int child : old.nodes[i].children) {
            int mask = (1 << old.nodes[child].content.size()) - 1;
            auto it = rowIds.find({child, mask});
            require(it != rowIds.end(), "fold without its full local row");
            int rid = it->second;
            row(rid);
            rr.push_back(rid);  // std::map references stay valid while the recursion inserts
            for (int t : old.rows[rid].targets) {
                whole(t, hole);
                composed.insert(std::make_tuple(rid, t, hole));
            }
        }
    }
};

std::map<int, int> renumber(const std::set<int> &kept) {
    std::map<int, int> m;
    int k = 0;
    for (int i : kept)
        m[i] = k++;
    return m;
}
}  // namespace

std::string idsText(const JobIds &ids) {
    std::string s = "[";
    for (size_t k = 0; k < ids.size(); k++)
        s += (k ? "," : "") + std::to_string(ids[k]);
    return s + "]";
}

std::string jobKey(const JobIds &ids) {
    return sha256Hex(idsText(ids)).substr(0, 24);
}

Part orbitRepresentative(const Part &nu, int n) {
    size_t d = (size_t)n / 2;
    return strip(std::min(padTo(strip(nu), d), padTo(boxComplement(strip(nu), (int)d, n), d)));
}

TowerPlan componentPlan(const TowerPlan &whole, const std::vector<Part> &orbits) {
    int n = whole.n, d = n / 2;
    require(whole.jackson && n % 2 == 0, "components need the Jackson-restricted plan of an even order");
    require(!orbits.empty(), "empty component");
    std::set<Part> wanted, reps;
    for (auto &nu : orbits) {
        wanted.insert(strip(nu));
        wanted.insert(strip(boxComplement(strip(nu), d, n)));
        reps.insert(orbitRepresentative(nu, n));
    }
    std::map<Part, const TowerEnd *> prior;
    std::set<Part> support, endpoints;
    for (auto &e : whole.end) {
        prior[e.nu] = &e;
        if (e.contributes && wanted.count(e.nu))
            support.insert(e.nu);
    }
    endpoints = support;
    for (auto &nu : support)
        endpoints.insert(boxComplement(nu, d, n));
    require(endpoints == wanted, "an orbit without contributing member or missing from the plan");
    TowerPlan out;
    out.n = n;
    out.jackson = true;
    for (auto &e : whole.end)
        if (endpoints.count(e.nu)) {
            TowerEnd x = e;
            bool in = support.count(e.nu) > 0;
            x.weight = in ? endWeight(e.nu, n - 1) : mpz_class(0);
            x.contributes = in;
            require(x.weight == e.weight && x.contributes == e.contributes,
                    "weights differ from the whole plan");
            out.end.push_back(x);
        }
    Closure c(whole);
    for (auto &e : out.end) {
        c.fold(e.left, false);
        c.fold(e.dualLeft, false);
    }
    std::map<int, int> ni = renumber(c.keptNodes), ri = renumber(c.keptRows);
    for (int i : c.keptNodes) {
        BasisNode x = whole.nodes[i];
        for (int &ch : x.children)
            ch = ni.at(ch);
        out.nodes.push_back(x);
    }
    for (int i : c.keptRows) {
        TowerRow r = whole.rows[i];
        r.source = ni.at(r.source);
        for (int &t : r.targets)
            t = ni.at(t);
        for (int &ch : r.children)
            ch = ri.at(ch);
        out.rows.push_back(r);
    }
    for (auto &e : out.end) {
        const TowerEnd &p = *prior.at(e.nu);
        e.left = ni.at(e.left);
        e.right = ni.at(e.right);
        e.dualLeft = ni.at(e.dualLeft);
        e.dualRight = ni.at(e.dualRight);
        auto same = [&](int a, int b) {
            const BasisNode &x = out.nodes[a], &y = whole.nodes[b];
            return x.nu == y.nu && x.content == y.content && x.q == y.q && x.ambient == y.ambient;
        };
        require(same(e.left, p.left) && same(e.right, p.right) && same(e.dualLeft, p.dualLeft) &&
                    same(e.dualRight, p.dualRight),
                "component nodes differ from the whole plan");
    }
    for (int i : c.full)
        out.full.insert(ni.at(i));
    for (auto &w : c.wholes)
        out.wholes.insert({ni.at(w.first), w.second});
    for (auto &t : c.composed)
        out.composed.insert(std::make_tuple(ri.at(std::get<0>(t)), ni.at(std::get<1>(t)), std::get<2>(t)));
    for (auto &f : c.folds) {
        std::vector<int> rr;
        for (int r : f.second)
            rr.push_back(ri.at(r));
        out.folds[{ni.at(f.first.first), f.first.second}] = rr;
    }
    require(planInventory(out).orbits == reps.size(), "component orbit count");
    return out;
}

const std::vector<int> &productionOddBoundaries() {
    // inputs/production-options.json, odd_batches: 17 consecutive ranges of the 2550 end types of AT(15)
    static const std::vector<int> b{0,   142, 186,  284,  418,  462,  487,  497,  525,
                                    655, 911, 1167, 1423, 1679, 1935, 2191, 2447, 2550};
    return b;
}

std::vector<JobIds> packetSchedule(const TowerPlan &whole, int batchSize) {
    require(batchSize > 0, "batch size must be positive");
    int n = whole.n;
    std::vector<JobIds> groups;
    if (n % 2) {
        size_t ends = whole.end.size();
        if (n == 15 && batchSize >= 256) {
            const auto &b = productionOddBoundaries();
            require((size_t)b.back() == ends, "AT(15) production batches need the 2550 end types");
            for (size_t k = 0; k + 1 < b.size(); k++) {
                JobIds g;
                for (int i = b[k]; i < b[k + 1]; i++)
                    g.push_back(i);
                groups.push_back(g);
            }
            return groups;
        }
        size_t step = (size_t)std::min(256, batchSize);
        for (size_t i = 0; i < ends; i += step) {
            JobIds g;
            for (size_t k = i; k < std::min(ends, i + step); k++)
                g.push_back((int64_t)k);
            groups.push_back(g);
        }
        return groups;
    }
    if (n < 16)
        return {JobIds{}};  // the whole Jackson plan in one kernel process
    struct Rep {
        int64_t q;
        Part nu;
    };
    std::vector<Rep> reps;
    for (auto &e : whole.end) {
        size_t d = (size_t)n / 2;
        if (padTo(e.nu, d) <= padTo(boxComplement(e.nu, (int)d, n), d))
            reps.push_back({whole.nodes[e.left].q, e.nu});
    }
    std::sort(reps.begin(), reps.end(),
              [](const Rep &a, const Rep &b) { return a.q != b.q ? a.q < b.q : a.nu < b.nu; });
    JobIds group;
    int64_t cost = 0;
    for (auto &r : reps) {
        if (!group.empty() && ((int)group.size() >= batchSize || cost + r.q * r.q > 64000000)) {
            groups.push_back(group);
            group.clear();
            cost = 0;
        }
        group.push_back((int64_t)pack(r.nu, 5));
        cost += r.q * r.q;
    }
    if (!group.empty())
        groups.push_back(group);
    return groups;
}

JobIds targetJob(const TowerPlan &whole, const Part &target) {
    Part nu = strip(target);
    size_t index = whole.end.size();
    for (size_t i = 0; i < whole.end.size(); i++)
        if (whole.end[i].nu == nu)
            index = i;
    require(index < whole.end.size(),
            "end type " + partitionText(nu) + " is not in the plan of order " + std::to_string(whole.n));
    if (whole.n % 2)
        return {(int64_t)index};
    require(whole.n == 16, "the even kernel computes single orbits only for n = 16");
    return {(int64_t)pack(orbitRepresentative(nu, whole.n), 5)};
}

TowerPlan jobPlan(const TowerPlan &whole, const JobIds &ids) {
    if (whole.n % 2) {
        std::vector<int> e(ids.begin(), ids.end());
        return oddSubset(whole, e);
    }
    if (whole.n < 16) {
        require(ids.empty(), "below 16 the even kernel runs the whole plan");
        return whole;
    }
    std::vector<Part> orbits;
    for (int64_t v : ids)
        orbits.push_back(unpack((uint64_t)v, 5));
    return componentPlan(whole, orbits);
}

std::string exportJobPlan(const TowerPlan &plan) {
    if (plan.n % 2)
        return exportTower(plan, -1);
    return exportTower(plan, plan.n == 16 ? 1 : 0);
}

TowerPlan parseJacksonTower(const std::string &text) {
    std::istringstream in(text);
    std::string header;
    in >> header;
    TowerPlan p;
    p.jackson = true;
    if (header == "ATBLOCKS_JACKSON_J_V1") {
        int m, component;
        in >> p.n >> m >> component;
    } else
        require(header == "ATBLOCKS_SHAPE5_V1", "unknown plan header " + header);
    size_t count;
    in >> count;
    p.nodes.resize(count);
    for (size_t i = 0; i < count; i++) {
        BasisNode &x = p.nodes[i];
        uint64_t code;
        size_t len, children;
        int full;
        in >> code >> len >> x.q >> full;
        x.nu = unpack(code, 5);
        x.content.resize(len);
        for (auto &c : x.content)
            in >> c;
        in >> children;
        x.children.resize(children);
        for (auto &c : x.children)
            in >> c;
        if (full)
            p.full.insert((int)i);
    }
    for (auto &x : p.nodes) {
        x.ambient = 1;
        if (!x.children.empty()) {
            x.ambient = 0;
            for (int c : x.children)
                x.ambient += p.nodes.at((size_t)c).q;
        }
    }
    in >> count;
    p.rows.resize(count);
    for (auto &r : p.rows) {
        size_t targets;
        in >> r.source >> r.mask >> targets;
        r.targets.resize(targets);
        for (auto &t : r.targets)
            in >> t;
    }
    in >> count;
    for (size_t i = 0; i < count; i++) {
        int node, hole;
        in >> node >> hole;
        p.wholes.insert({node, hole != 0});
    }
    in >> count;
    for (size_t i = 0; i < count; i++) {
        int row, target, hole;
        in >> row >> target >> hole;
        p.composed.insert(std::make_tuple(row, target, hole != 0));
    }
    int n;
    in >> n >> count;
    require(p.n == 0 || p.n == n, "plan order");
    p.n = n;
    for (size_t i = 0; i < count; i++) {
        TowerEnd e;
        uint64_t code;
        std::string weight;
        in >> code >> weight >> e.left >> e.right >> e.dualLeft >> e.dualRight;
        e.nu = unpack(code, 5);
        e.weight = mpz_class(weight);
        e.contributes = e.weight != 0;
        p.end.push_back(e);
    }
    require((bool)in, "truncated plan text");
    // local rows are not exported with their children; rebuild them from the node children (a row of
    // (node, mask) has the rows of (child, mask without the last colour) as children)
    std::map<std::pair<int, int>, int> rowIds;
    for (size_t i = 0; i < p.rows.size(); i++)
        rowIds[{p.rows[i].source, p.rows[i].mask}] = (int)i;
    for (auto &r : p.rows) {
        const BasisNode &x = p.nodes.at((size_t)r.source);
        int sub = r.mask & ((1 << (x.content.size() - 1)) - 1);
        if (x.content.size() <= 1)
            continue;
        for (int c : x.children) {
            auto it = rowIds.find({c, sub});
            require(it != rowIds.end(), "local row without its lower row");
            r.children.push_back(it->second);
        }
    }
    return p;
}

PlanInventory planInventory(const TowerPlan &p) {
    PlanInventory v;
    int n = p.n, d = n / 2;
    v.endpoints = p.end.size();
    for (auto &e : p.end) {
        v.contributing += e.contributes;
        v.helpers += !e.contributes;
        bool orbit = n % 2 || padTo(e.nu, (size_t)d) <= padTo(boxComplement(e.nu, d, n), (size_t)d);
        if (!orbit)
            continue;
        v.orbits++;
        const BasisNode &x = p.nodes[e.left];
        if (x.q > v.maxRank) {
            v.maxRank = x.q;
            v.maxAmbient = x.ambient;
        }
        v.rankCubes += (long double)x.q * x.q * x.q;
    }
    v.nodes = p.nodes.size();
    v.fullNodes = p.full.size();
    v.rows = p.rows.size();
    v.wholes = p.wholes.size();
    v.composed = p.composed.size();
    for (int i : p.full)
        v.basisEntries += p.nodes[i].q * p.nodes[i].ambient;
    for (auto &r : p.rows) {
        int64_t s = 0;
        for (int t : r.targets)
            s += p.nodes[t].q;
        v.localEntries += p.nodes[r.source].q * s;
    }
    for (auto &w : p.wholes)
        v.wholeEntries += p.nodes[w.first].q * p.nodes[w.first].q;
    for (auto &c : p.composed)
        v.composedEntries += p.nodes[p.rows[std::get<0>(c)].source].q * p.nodes[std::get<1>(c)].q;
    return v;
}
}  // namespace atblocks
