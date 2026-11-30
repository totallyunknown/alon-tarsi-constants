// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Exact CRT of the atblocks calculator (see crt.h).
#include "atblocks/crt.h"
#include "core/combinatorics.h"
#include "core/modular.h"
#include <cstdio>

namespace atblocks {
namespace {
void require(bool ok, const std::string &what) {
    if (!ok)
        throw std::runtime_error("atblocks CRT: " + what);
}
mpz_class Z(uint64_t x) {
    return mpz_class(std::to_string(x));
}
std::string factorization(const std::vector<std::pair<int, int>> &exponents) {
    std::string s;
    for (auto &pe : exponents) {
        if (!s.empty())
            s += " ";
        s += std::to_string(pe.first);
        if (pe.second > 1)
            s += "^" + std::to_string(pe.second);
    }
    return s.empty() ? "1" : s;
}
// the divisor stated in Corollary 2.5 of the paper; the computed divisor must be this one
std::vector<std::pair<int, int>> statedDivisor(int n) {
    if (n == 15)
        return {{2, 47}, {3, 12}, {5, 3}, {7, 1}};
    if (n == 16)
        return {{2, 53}, {3, 10}, {5, 1}, {7, 1}, {11, 1}, {13, 1}};
    return {};
}
// the divisor and the fixed congruence of AT(n)/d used for order n
void quotientData(int n, mpz_class &d, std::vector<std::pair<int, int>> &exponents, mpz_class &fixedModulus,
                  mpz_class &fixedResidueOfAT) {
    d = 1;
    exponents.clear();
    fixedModulus = 1;
    fixedResidueOfAT = 0;
    if (n <= 14)
        return;
    d = paperDivisor(n, &exponents);
    require(exponents == statedDivisor(n), "the divisor differs from Corollary 2.5");
    if (n == 15) {
        fixedModulus = 169;
        fixedResidueOfAT = berndsenResidue(13);
    }
}
}  // namespace

FieldSchedule fieldSchedule(int n) {
    if (n < 3 || n > 16)
        throw std::runtime_error("atblocks: supported orders 3..16");
    mpz_class d, fixedModulus, fixedResidue;
    std::vector<std::pair<int, int>> exponents;
    quotientData(n, d, exponents, fixedModulus, fixedResidue);
    // reference kernel: primes below 2^31; optimized kernels: primes between 58957 and 2^16
    const uint64_t top = n <= 14 ? 2147483647ull : 65535ull, low = n <= 14 ? 2147400000ull : 58957ull;
    FieldSchedule s;
    mpz_class m = fixedModulus;
    for (uint64_t p = top; p > low; p -= 2) {
        if (!isPrime(p))
            continue;
        if (exceedsTwiceBound(n, d * m)) {
            s.control = p;
            return s;
        }
        mpz_class g, P = Z(p), dm = d * fixedModulus;
        mpz_gcd(g.get_mpz_t(), P.get_mpz_t(), dm.get_mpz_t());
        require(g == 1, "candidate prime divides the divisor");
        s.primary.push_back(p);
        m *= P;
    }
    throw std::runtime_error("atblocks CRT: not enough candidate primes");
}

std::pair<mpz_class, mpz_class> rawCrt(const std::vector<std::pair<mpz_class, mpz_class>> &pairs) {
    mpz_class m = 1;
    for (size_t i = 0; i < pairs.size(); i++) {
        require(pairs[i].second >= 0 && pairs[i].second < pairs[i].first, "noncanonical residue");
        for (size_t j = 0; j < i; j++) {
            mpz_class g;
            mpz_gcd(g.get_mpz_t(), pairs[i].first.get_mpz_t(), pairs[j].first.get_mpz_t());
            require(g == 1, "noncoprime moduli");
        }
        m *= pairs[i].first;
    }
    mpz_class value = 0;
    for (auto &pr : pairs) {
        mpz_class c = m / pr.first;
        value += pr.second * c * invMod(c, pr.first);
    }
    value = modNonneg(value, m);
    if (2 * value > m)
        value -= m;
    return {value, m};
}

Reconstruction reconstruct(int n, const std::vector<std::pair<uint64_t, uint64_t>> &pairs) {
    FieldSchedule s = fieldSchedule(n);
    std::map<uint64_t, uint64_t> given;
    for (auto &pr : pairs) {
        require(pr.second < pr.first, "noncanonical residue");
        require(given.emplace(pr.first, pr.second).second, "field given twice");
    }
    for (uint64_t p : s.primary)
        require(given.count(p) == 1, "missing primary field " + std::to_string(p));
    const bool hasControl = given.count(s.control) == 1;
    require(given.size() == s.primary.size() + (hasControl ? 1 : 0), "field outside the schedule");

    Reconstruction R;
    mpz_class fixedModulus, fixedResidue;
    std::vector<std::pair<int, int>> exponents;
    quotientData(n, R.divisor, exponents, fixedModulus, fixedResidue);
    const mpz_class &d = R.divisor;
    std::vector<std::pair<mpz_class, mpz_class>> moduli;  // residues of AT(n)/d
    for (uint64_t p : s.primary) {
        mpz_class P = Z(p);
        moduli.push_back({P, modNonneg(Z(given[p]) * invMod(d, P), P)});
    }
    mpz_class fixedQuotient = 0;
    if (fixedModulus > 1) {
        fixedQuotient = modNonneg(fixedResidue * invMod(d, fixedModulus), fixedModulus);
        moduli.push_back({fixedModulus, fixedQuotient});
    }
    auto v = rawCrt(moduli);
    R.modulus = v.second;
    require(exceedsTwiceBound(n, d * R.modulus), "the moduli do not determine AT(n) under the bound");
    R.at = v.first * d;
    require(withinBound(n, R.at), "the reconstruction exceeds the bound");
    for (auto &pr : moduli)  // the integer has the given residues (a check of the CRT itself)
        require(modNonneg(v.first, pr.first) == pr.second, "CRT result does not have the given residues");

    char margin[64];
    snprintf(margin, sizeof margin, "%.2f", log2(d.get_d()) + log2(R.modulus.get_d()) - 1 - log2Bound(n));
    const std::string fields =
        std::to_string(s.primary.size()) + (s.primary.size() == 1 ? " primary field" : " primary fields");
    std::string line = "symmetric CRT";
    if (n <= 14)
        line += " of AT over " + fields + "; modulus > 2 * bound of " + boundName(n);
    else
        line += " of AT/d over " + fields +
                (fixedModulus > 1 ? " and AT/d = " + fixedQuotient.get_str() + " mod " + fixedModulus.get_str() +
                                        " (Berndsen, AT mod 13^2 = " + fixedResidue.get_str() + ")"
                                  : std::string()) +
                ", d = " + factorization(exponents) + " (Corollary 2.5); d * modulus > 2 * bound of " + boundName(n);
    line += std::string(", margin ") + margin + " bits";
    R.checks.push_back(line);
    if (hasControl) {
        require(modNonneg(R.at, Z(s.control)) == Z(given[s.control]), "control field " +
                                                                           std::to_string(s.control) + " disagrees");
        R.control = s.control;
        R.checks.push_back("control field " + std::to_string(s.control) + " agrees");
    } else {
        R.checks.push_back("no control field given (the next prime would be " + std::to_string(s.control) + ")");
    }
    return R;
}
}  // namespace atblocks
