// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Whole-AT plan of the reference kernel (see whole_plan.h).
// Node and row numbering follow the insertion order of the original planner, so the exported text is
// identical to the archived plans.
#include "atblocks/whole_plan.h"
#include "core/combinatorics.h"

namespace atblocks {
namespace {
typedef std::tuple<Part, Content, Content> RowKey;  // (nu, content, delta)

// DemandPlan: backwards closure of the requested local-row targets
struct DemandPlan {
    BasisPlan basis;
    std::map<RowKey, std::set<Part>> demands, allowed, propagated;
    std::set<RowKey> rootKeys;
    explicit DemandPlan(int width) : basis(width) {}

    static Content minus(const Content &c, const Content &delta) {
        Content t(c.size());
        for (size_t i = 0; i < c.size(); i++)
            t[i] = c[i] - delta[i];
        return t;
    }

    void request(const Part &nu, const Content &c, const Content &delta, const std::set<Part> *targets) {
        RowKey key(nu, c, delta);
        Content target = minus(c, delta);
        auto ait = allowed.find(key);
        if (ait == allowed.end()) {
            int strip = 0;
            for (int x : delta)
                strip += x;
            const auto &dims = basis.mult.of(target);
            std::set<Part> s;
            for (const Part &lam : plethysm::pieriPredecessors(nu, strip)) {
                auto d = dims.find(lam);
                if (lam.size() <= c.size() && d != dims.end() && d->second)
                    s.insert(lam);
            }
            ait = allowed.emplace(key, std::move(s)).first;
        }
        const std::set<Part> &ok = ait->second;
        std::set<Part> wanted;
        if (!targets)
            wanted = ok;
        else
            for (const Part &t : *targets)
                if (ok.count(t))
                    wanted.insert(t);
        if (wanted.empty())
            return;
        std::set<Part> &old = demands[key];
        std::set<Part> fresh;
        for (const Part &w : wanted)
            if (!old.count(w))
                fresh.insert(w);
        if (fresh.empty())
            return;
        old.insert(fresh.begin(), fresh.end());
        int source = basis.add(nu, c);
        std::vector<int> targetIds;
        for (const Part &lam : fresh)
            targetIds.push_back(basis.add(lam, target));
        if (c.size() == 1)
            return;
        std::set<Part> zetas;
        for (int i : targetIds)
            for (int j : basis.nodes[i].children)
                zetas.insert(basis.nodes[j].nu);
        std::set<Part> &done = propagated[key];
        for (const Part &z : done)
            zetas.erase(z);
        if (zetas.empty())
            return;
        done.insert(zetas.begin(), zetas.end());
        Content c1(c.begin(), c.end() - 1), d1(delta.begin(), delta.end() - 1);
        std::vector<int> children = basis.nodes[source].children;
        for (int i : children) {
            Part child = basis.nodes[i].nu;
            request(child, c1, d1, &zetas);
        }
    }

    void root(const Part &nu, const Content &c, const Content &delta, const std::set<Part> &targets) {
        rootKeys.insert(RowKey(nu, c, delta));
        request(nu, c, delta, &targets);
    }

    void finalize(WholePlan &out) {
        std::vector<RowKey> keys;
        for (auto &kv : demands)
            keys.push_back(kv.first);
        std::stable_sort(keys.begin(), keys.end(), [](const RowKey &x, const RowKey &y) {
            size_t lx = std::get<1>(x).size(), ly = std::get<1>(y).size();
            if (lx != ly)
                return lx < ly;
            return x < y;
        });
        out.rows.clear();
        out.rowRoots.clear();
        for (auto &key : keys) {
            const Part &nu = std::get<0>(key);
            const Content &c = std::get<1>(key), &delta = std::get<2>(key);
            PlanRow row;
            row.source = basis.ids.at({nu, c});
            row.mask = 0;
            for (size_t i = 0; i < delta.size(); i++)
                row.mask |= delta[i] << i;
            Content target = minus(c, delta);
            for (const Part &lam : demands[key])
                row.targets.push_back(basis.ids.at({lam, target}));
            if (rootKeys.count(key))
                out.rowRoots.push_back((int)out.rows.size());
            out.rows.push_back(row);
        }
    }
};
}  // namespace

WholePlan makeWholePlan(int n, bool both) {
    if (n < 3 || n > 15)
        throw std::runtime_error("atblocks plan: order 3..15");
    double t0 = nowSeconds();
    WholePlan out;
    out.n = n;
    out.both = both;
    bool odd = n & 1;
    int a = n / 2, b = (n + 1) / 2, m = odd ? n - 1 : n;
    out.m = m;
    std::vector<EndType> types = blockTypes(a, b, m);
    DemandPlan plan(m);
    for (auto &t : types) {
        WholeEnd e;
        e.nu = t.nu;
        e.weight = endWeight(t.nu, m);
        if (e.weight != endWeightHookContent(t.nu, m))
            throw std::runtime_error("atblocks plan: Weyl and hook-content weights differ");
        e.left = plan.basis.add(t.nu, Content(a, b));
        e.right = plan.basis.add(t.nu, Content(b, a));
        e.dualLeft = plan.basis.add(boxComplement(t.nu, a, m), Content(a, odd ? a - 1 : a));
        e.dualRight = plan.basis.add(boxComplement(t.nu, b, m), Content(b, odd ? b - 1 : b));
        out.ends.push_back(e);
    }
    auto family = [&](const std::string &name, const std::vector<Part> &roots, int steps, int strip,
                      std::function<Content(int)> content, std::function<Content(int)> delta) {
        std::set<Part> active(roots.begin(), roots.end());
        int count = 0;
        for (int k = 0; k < steps; k++) {
            Content c = content(k), dd = delta(k);
            std::set<Part> future;
            for (auto &kv : plethysm::expand(steps - k - 1, strip, (int)c.size(), m))
                future.insert(kv.first);
            std::set<Part> following;
            for (const Part &nu : active) {
                plan.root(nu, c, dd, future);
                auto it = plan.demands.find(RowKey(nu, c, dd));
                if (it != plan.demands.end())
                    following.insert(it->second.begin(), it->second.end());
                count++;
            }
            active = following;
        }
        out.families[name] = count;
    };
    std::vector<Part> nus;
    for (auto &t : types)
        nus.push_back(t.nu);
    if (odd) {
        if (both)
            family(
                "B", nus, a, b, [&](int k) { return Content(b, a - k); }, [&](int) { return Content(b, 1); });
        family("C", nus, b, a, [&](int k) { return Content(a, b - k); }, [&](int) { return Content(a, 1); });
        for (int d : {a, b}) {
            std::vector<Part> roots;
            for (auto &nu : nus)
                roots.push_back(boxComplement(nu, d, m));
            family(
                d == a ? "A" : "D", roots, d, d - 1,
                [d](int k) {
                    Content c(k, d - k);
                    c.insert(c.end(), d - k, d - k - 1);
                    return c;
                },
                [d](int k) {
                    Content c(d, 1);
                    c[k] = 0;
                    return c;
                });
        }
    } else
        family(
            "Theta", nus, a, b, [&](int k) { return Content(b, a - k); }, [&](int) { return Content(b, 1); });
    plan.finalize(out);
    out.nodes = plan.basis.nodes;
    out.seconds = nowSeconds() - t0;
    return out;
}

std::string exportPlan(const WholePlan &plan) {
    std::ostringstream s;
    s << plan.nodes.size() << "\n";
    for (auto &x : plan.nodes) {
        s << pack(x.nu) << " " << x.content.size() << " " << x.q;
        for (int c : x.content)
            s << " " << c;
        s << " " << x.children.size();
        for (int c : x.children)
            s << " " << c;
        s << "\n";
    }
    s << "0\n";  // basis roots: none are requested by the demand plan
    s << plan.rows.size() << "\n";
    for (auto &r : plan.rows) {
        s << r.source << " " << r.mask << " " << r.targets.size();
        for (int t : r.targets)
            s << " " << t;
        s << "\n";
    }
    s << plan.rowRoots.size();
    for (int r : plan.rowRoots)
        s << " " << r;
    s << "\n";
    s << plan.n << " " << (plan.both ? 1 : 0) << " " << plan.ends.size() << "\n";
    for (auto &e : plan.ends)
        s << pack(e.nu) << " " << e.weight.get_str() << " " << e.left << " " << e.right << " " << e.dualLeft
          << " " << e.dualRight << "\n";
    return s.str();
}

int64_t WholePlan::basisEntries() const {
    int64_t s = 0;
    for (auto &x : nodes)
        s += x.q * x.ambient;
    return s;
}
int64_t WholePlan::localEntries() const {
    int64_t s = 0;
    for (auto &r : rows)
        for (int t : r.targets)
            s += nodes[r.source].q * nodes[t].q;
    return s;
}
int64_t WholePlan::largestRank() const {
    int64_t s = 0;
    for (auto &x : nodes)
        s = std::max(s, x.q);
    return s;
}
int64_t WholePlan::largestAmbient() const {
    int64_t s = 0;
    for (auto &x : nodes)
        s = std::max(s, x.ambient);
    return s;
}
}  // namespace atblocks
