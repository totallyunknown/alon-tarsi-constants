// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Validation and normalization of one atblocks field (see field.h).
#include "atblocks/field.h"
#include "core/modular.h"

namespace atblocks {
static void require(bool ok, const std::string &what) {
    if (!ok)
        throw std::runtime_error("atblocks field: " + what);
}

Part partner(const Part &nu, int n) {
    Part padded(nu);
    padded.resize(std::max<size_t>(nu.size(), (size_t)(n / 2)), 0);
    Part out;
    for (auto it = padded.rbegin(); it != padded.rend(); ++it)
        if (n - *it)
            out.push_back(n - *it);
    return out;
}

static Part padTo(const Part &nu, size_t d) {
    Part p(nu);
    if (p.size() < d)
        p.resize(d, 0);
    return p;
}
static Part strip(const Part &nu) {
    Part p;
    for (int x : nu)
        if (x)
            p.push_back(x);
    return p;
}

std::map<Part, uint64_t> validateTraces(const Json &x, int n, const Catalogue &expected, Kernel kind) {
    require(x["status"].str() == "complete" && x["n"].integer() == n, "incomplete output or wrong order");
    int64_t p = x["prime"].integer();
    require(p > n && isPrime((uint64_t)p), "invalid prime");
    int bits = shapeBits(kind);
    if (x.has("shape_bits"))
        require(x["shape_bits"].integer() == bits, "wrong shape encoding");
    for (const char *key : {"bases", "rows", "types"}) {
        std::string planned = std::string(key) + "_planned", completed = std::string(key) + "_completed";
        if (x.has(planned))
            require(x[completed].integer() == x[planned].integer() && x[planned].integer() > 0,
                    std::string("unfinished ") + key);
    }
    std::map<Part, uint64_t> traces;
    const Json &blocks = x["blocks"];
    for (size_t i = 0; i < blocks.size(); i++) {
        const Json &b = blocks.at(i);
        Part nu = unpack((uint64_t)b["nu"].integer(), bits);
        int64_t t = b["trace"].integer();
        require(t >= 0 && t < p, "noncanonical trace residue");
        require(traces.emplace(nu, (uint64_t)t).second, "duplicate block type");
    }
    require(traces.size() == expected.size(), "missing or extra block types");
    for (auto &kv : expected)
        require(traces.count(kv.first), "missing block type " + partitionText(kv.first));
    if (n % 2 == 0)
        for (auto &kv : traces) {
            auto it = traces.find(partner(kv.first, n));
            require(it != traces.end() && it->second == kv.second, "Hodge trace mismatch");
        }
    if (kind == Kernel::Even) {
        require(x["formulation"].str() == "even_jackson_restricted_J" &&
                    x["kernel_exponent"].integer() == n && x["coefficient_exponent"].integer() == n - 1 &&
                    x["coefficient_mask"].str() == "J-I" && x["trace_kind"].str() == "J" &&
                    x["geometry"].size() == 2 && x["geometry"].intAt(0) == n / 2 &&
                    x["geometry"].intAt(1) == n / 2,
                "Jackson normalization metadata");
        size_t d = (size_t)n / 2;
        std::map<Part, Part> canon;
        std::set<Part> reps;
        for (auto &kv : expected) {
            Part a = padTo(kv.first, d), b = padTo(partner(kv.first, n), d);
            canon[kv.first] = std::min(a, b);
            reps.insert(strip(canon[kv.first]));
        }
        const Json &orbits = x["orbits"];
        std::set<Part> seen;
        for (size_t i = 0; i < orbits.size(); i++) {
            const Json &z = orbits.at(i);
            Part nu = unpack((uint64_t)z["nu"].integer(), 5);
            require(seen.insert(nu).second, "duplicate orbit");
            auto e = expected.find(nu);
            require(e != expected.end() && reps.count(nu), "orbit coverage");
            int64_t q = e->second.rank, D = e->second.ambient;
            require(z["rank"].integer() == q && z["ambient"].integer() == D &&
                        (uint64_t)z["trace"].integer() == traces[nu],
                    "orbit rank/trace");
            const Json &pv = z["pivots"];
            require((int64_t)pv.size() == q, "invalid pivots");
            std::vector<int64_t> piv;
            for (size_t k = 0; k < pv.size(); k++)
                piv.push_back(pv.intAt(k));
            std::sort(piv.begin(), piv.end());
            require(std::adjacent_find(piv.begin(), piv.end()) == piv.end() &&
                        (piv.empty() || (piv.front() >= 0 && piv.back() < D)),
                    "invalid pivots");
        }
        require(seen == reps, "orbit coverage");
        for (size_t i = 0; i < blocks.size(); i++) {
            const Json &b = blocks.at(i);
            Part nu = unpack((uint64_t)b["nu"].integer(), 5);
            require(unpack((uint64_t)b["computed_from"].integer(), 5) == strip(canon[nu]),
                    "invalid Hodge origin");
        }
    }
    return traces;
}

std::pair<mpz_class, mpz_class> normalized(const std::map<Part, uint64_t> &traces, int n,
                                           const Catalogue &expected, Kernel kind) {
    mpz_class total = 0;
    for (auto &kv : traces)
        total += expected.at(kv.first).weight * mpz_class(std::to_string(kv.second));
    if (n % 2 == 0 && (n / 2) % 2)
        total = -total;
    if ((n * (n - 1) / 2) % 2)
        total = -total;
    mpz_class den;
    if (kind == Kernel::Even)
        den = fact(n / 2) * fact(n / 2) * fact(n - 1);
    else
        den = fact(n - 1) * (n % 2 == 0 ? fact(n) : mpz_class(1));
    return {total, den};
}

uint64_t fieldResidue(const Json &x, int n, const Catalogue &expected, Kernel kind) {
    auto traces = validateTraces(x, n, expected, kind);
    mpz_class p = x["prime"].bigint();
    auto nd = normalized(traces, n, expected, kind);
    mpz_class residue = modNonneg(nd.first * invMod(nd.second, p), p);
    require(residue == x["AT_residue"].bigint(), "whole AT normalization mismatch");
    if (kind == Kernel::Even && x.has("weighted_J_sum_residue")) {
        mpz_class s = 0;
        for (auto &kv : traces)
            s += expected.at(kv.first).weight * mpz_class(std::to_string(kv.second));
        require(modNonneg(s, p) == x["weighted_J_sum_residue"].bigint(), "weighted J sum mismatch");
    }
    const Json *c = x.find("coefficient_residue");
    if (c && !c->isNull()) {
        mpz_class coefficient = nd.first;
        if ((n * (n - 1) / 2) % 2)
            coefficient = -coefficient;
        coefficient = modNonneg(coefficient, p);
        if (kind == Kernel::Even)
            coefficient = modNonneg(coefficient * invMod(fact(n / 2) * fact(n / 2), p), p);
        require(coefficient == c->bigint(), "determinant coefficient mismatch");
    }
    return residue.get_ui();
}
}  // namespace atblocks
