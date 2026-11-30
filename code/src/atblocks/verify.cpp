// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Verification of the archived AT(13) .. AT(16) (see verify.h).
#include "atblocks/verify.h"
#include "atblocks/calculator.h"
#include "core/modular.h"
#include "core/sha256.h"
#include <sys/stat.h>

namespace atblocks {
static void require(bool ok, const std::string &what) {
    if (!ok)
        throw std::runtime_error("atblocks verify: " + what);
}
static bool exists(const std::string &path) {
    struct stat st;
    return stat(path.c_str(), &st) == 0 && S_ISREG(st.st_mode);
}

bool archiveExists(const std::string &archive) {
    return exists(archive + "/evidence/index.json");
}

long compareArchivedEvenTraces(const std::string &archive, int n, uint64_t prime,
                               const std::map<Part, uint64_t> &traces, bool &equal) {
    std::string ref = archive + "/inputs/even-" + std::to_string(n) + "/reference.json";
    equal = false;
    if (!exists(ref))
        return -1;
    Json x = readJson(ref);
    size_t idx = 0;
    const Json *primes = x.find("primes");  // several fields: one trace per prime
    if (primes) {
        bool found = false;
        for (size_t i = 0; i < primes->size(); i++)
            if ((uint64_t)primes->intAt(i) == prime)
                idx = i, found = true;
        if (!found)
            return -1;
    }
    const Json &blocks = x["blocks"];
    long compared = 0;
    equal = true;
    for (size_t i = 0; equal && i < blocks.size(); i++) {
        const Json &b = blocks.at(i);
        const Json &t = b["trace"];
        uint64_t want = (uint64_t)(t.type == Json::Int ? t.integer() : t.intAt(idx));
        auto it = traces.find(unpack((uint64_t)b["nu"].integer(), 5));
        equal = it != traces.end() && it->second == want;
        compared++;
    }
    return compared;
}

PackageCheck verifyPackage(const std::string &archive) {
    Json manifest = readJson(archive + "/MANIFEST.json");
    PackageCheck c;
    for (auto &kv : manifest["files"].obj) {
        require(kv.first.find("..") == std::string::npos && !kv.first.empty() && kv.first[0] != '/',
                "path outside package");
        c.files++;
        std::string path = archive + "/" + kv.first;
        if (!exists(path)) {
            c.missing++;
            continue;
        }
        require(sha256File(path) == kv.second.str(), "package checksum mismatch: " + kv.first);
        c.present++;
    }
    return c;
}

static std::vector<int64_t> ints(const Json &a) {
    std::vector<int64_t> v;
    for (size_t k = 0; k < a.size(); k++)
        v.push_back(a.intAt(k));
    return v;
}
template <class T> static std::vector<int64_t> widen(const std::vector<T> &a) {
    return std::vector<int64_t>(a.begin(), a.end());
}

// the archived catalogue (the plan the archived modules were computed with) against the C++ tower planner:
// every node, row, end type, full basis, whole operator and composed block
static std::string compareTower(const Json &p, int n) {
    TowerPlan t = fullTower(n);
    if (n % 2 == 0)
        t = restrictedPlan(t);
    const Json &nodes = p["nodes"], &rows = p["rows"], &end = p["end"];
    require(nodes.size() == t.nodes.size(), "tower plan: number of nodes");
    for (size_t i = 0; i < t.nodes.size(); i++) {
        const Json &x = nodes.at(i);
        const BasisNode &y = t.nodes[i];
        require(ints(x["nu"]) == widen(y.nu) && ints(x["content"]) == widen(y.content) &&
                    x["q"].integer() == y.q && x["ambient"].integer() == y.ambient &&
                    ints(x["children"]) == widen(y.children),
                "tower plan: node " + std::to_string(i));
    }
    require(rows.size() == t.rows.size(), "tower plan: number of rows");
    for (size_t i = 0; i < t.rows.size(); i++) {
        const Json &x = rows.at(i);
        const TowerRow &y = t.rows[i];
        int mask = 0;
        for (size_t k = 0; k < x["delta"].size(); k++)
            mask |= (int)x["delta"].intAt(k) << k;
        require(x["source"].integer() == y.source && mask == y.mask &&
                    ints(x["targets"]) == widen(y.targets) && ints(x["children"]) == widen(y.children),
                "tower plan: row " + std::to_string(i));
    }
    require(ints(p["full_basis_nodes"]) == std::vector<int64_t>(t.full.begin(), t.full.end()),
            "tower plan: full bases");
    require(end.size() == t.end.size(), "tower plan: number of end types");
    for (size_t i = 0; i < t.end.size(); i++) {
        const Json &x = end.at(i);
        const TowerEnd &y = t.end[i];
        require(ints(x["nu"]) == widen(y.nu) && x["weight"].bigint() == y.weight &&
                    x["left"].integer() == y.left && x["right"].integer() == y.right &&
                    x["dual_left"].integer() == y.dualLeft && x["dual_right"].integer() == y.dualRight &&
                    (!x.has("contributes") || (x["contributes"].i != 0) == y.contributes),
                "tower plan: end type " + std::to_string(i));
    }
    const Json &wholes = p["whole_operators"], &composed = p["composed"];
    require(wholes.size() == t.wholes.size() && composed.size() == t.composed.size(),
            "tower plan: whole operators or composed blocks");
    size_t k = 0;
    for (auto &w : t.wholes) {
        const Json &x = wholes.at(k++);
        require(x["node"].integer() == w.first && (x["hole"].i != 0) == w.second,
                "tower plan: whole operator");
    }
    k = 0;
    for (auto &c : t.composed) {
        const Json &x = composed.at(k++);
        require(x["row"].integer() == std::get<0>(c) && x["target"].integer() == std::get<1>(c) &&
                    (x["hole"].i != 0) == std::get<2>(c),
                "tower plan: composed block");
    }
    return "C++ tower planner reproduces inputs/catalogue-" + std::to_string(n) + ".json.gz (" +
           std::to_string(t.nodes.size()) + " nodes, " + std::to_string(t.rows.size()) + " rows, " +
           std::to_string(t.wholes.size()) + " whole operators, " + std::to_string(t.composed.size()) +
           " composed blocks, " + std::to_string(t.end.size()) + " end types)";
}

// catalogue of the tower plans of 15 and 16
static Catalogue towerCatalogue(const std::string &path, int n, bool plans,
                                std::vector<std::string> &checks) {
    Json p = readJson(path);
    require(p["n"].integer() == n, "catalogue order");
    if (plans)
        checks.push_back(compareTower(p, n));
    const Json &nodes = p["nodes"], &end = p["end"];
    Catalogue c;
    for (size_t i = 0; i < end.size(); i++) {
        const Json &e = end.at(i);
        Part nu;
        for (size_t k = 0; k < e["nu"].size(); k++)
            nu.push_back((int)e["nu"].intAt(k));
        const Json &left = nodes.at((size_t)e["left"].integer());
        CatalogueEntry entry{e["weight"].bigint(), left["q"].integer(), left["ambient"].integer()};
        require(entry.weight == endWeightHookContent(nu, n - 1),
                "catalogue disagrees with the hook-content formula");
        require(c.emplace(nu, entry).second, "duplicate catalogue shape");
    }
    return c;
}

VerifyOrder verifyOrder(const std::string &archive, int n, bool plans) {
    require(n >= 13 && n <= 16, "archived orders are 13..16");
    double t0 = nowSeconds();
    VerifyOrder V;
    V.n = n;
    Json index = readJson(archive + "/evidence/index.json");
    const Json &item = index[std::to_string(n)];
    Kernel kind = n <= 14 ? Kernel::Reference : n == 15 ? Kernel::Odd : Kernel::Even;
    Catalogue cat;
    if (n <= 14) {
        WholePlan plan = makeWholePlan(n, false);
        cat = referenceCatalogue(plan);
        std::string archived = archive + "/inputs/reference-" + std::to_string(n) + ".plan";
        if (exists(archived)) {
            require(readFileText(archived) == exportPlan(plan), "C++ plan differs from the archived plan");
            V.checks.push_back("C++ planner reproduces inputs/reference-" + std::to_string(n) +
                               ".plan byte for byte");
        }
        V.checks.push_back("weights: Weyl dimensions of the planner equal the hook-content formula");
    } else {
        cat = towerCatalogue(archive + "/inputs/catalogue-" + std::to_string(n) + ".json.gz", n, plans,
                             V.checks);
        V.checks.push_back("catalogue weights equal the hook-content formula");
    }
    V.types = cat.size();
    // field schedule: the archived fields are the primary fields derived here, optionally followed by the control field
    FieldSchedule s = fieldSchedule(n);
    const Json &modules = item["modules"];
    require(modules.size() == s.primary.size() || modules.size() == s.primary.size() + 1,
            "archived fields differ from the derived schedule");
    V.checks.push_back("archived fields = the " + std::to_string(s.primary.size()) + " primary fields" +
                       (modules.size() > s.primary.size() ? " and the control field " + std::to_string(s.control)
                                                          : std::string(", no control field")) +
                       " of the schedule derived from the bound" + (n >= 15 ? ", divisor and congruence" : "") +
                       " of the paper");
    for (size_t i = 0; i < modules.size(); i++) {
        const Json &row = modules.at(i);
        uint64_t p = (uint64_t)row["prime"].integer();
        require(p == (i < s.primary.size() ? s.primary[i] : s.control), "archived field outside the schedule");
        std::string raw = readFileText(archive + "/" + row["path"].str());
        require(sha256Hex(raw) == row["decompressed_sha256"].str(), "original module checksum");
        Json x = parseJson(raw);
        std::string().swap(raw);
        require((uint64_t)x["prime"].integer() == p, "wrong evidence prime");
        uint64_t r = fieldResidue(x, n, cat, kind);
        V.residues.push_back({p, r});
    }
    V.checks.push_back("every module: original SHA-256, complete coverage of " + std::to_string(cat.size()) +
                       " end types, canonical residues, " + (n % 2 ? std::string("") : "Hodge pairs, ") +
                       (kind == Kernel::Even ? "orbit ranks and pivots, Hodge origins, " : "") +
                       "normalization equal to the kernel's AT residue");
    Reconstruction R = reconstruct(n, V.residues);
    for (auto &c : R.checks)
        V.checks.push_back(c);
    require(R.at.get_str() == item["AT"].str(), "different published AT value");
    V.checks.push_back("equal to the published value of evidence/index.json");
    if (n == 13 || n == 14) {  // independent congruence checks of the values of 13 and 14
        require(cat.size() == (n == 13 ? 424u : 2937u), "certificate: number of end types");
        require(modNonneg(R.at, 13) == (n == 13 ? 1 : 12), "certificate: AT modulo 13");
        require(n == 14 || modNonneg(R.at, 11) == 0, "certificate: AT(13) modulo 11");
        V.checks.push_back(std::string("certificate congruences: ") + (n == 13 ? "424" : "2937") +
                           " end types, AT = " + (n == 13 ? "1 mod 13 and 0 mod 11" : "-1 mod 13"));
    }
    V.at = R.at;
    V.fields = V.residues.size();
    V.seconds = nowSeconds() - t0;
    return V;
}
}  // namespace atblocks
