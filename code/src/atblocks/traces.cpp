// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Exact reconstruction of the single block traces of even order (see traces.h).
#include "atblocks/traces.h"
#include "atblocks/crt.h"
#include "core/combinatorics.h"
#include "core/modular.h"
#include <cmath>

namespace atblocks {
static void require(bool ok, const std::string &what) {
    if (!ok)
        throw std::runtime_error("atblocks traces: " + what);
}
static double log2z(const mpz_class &x) {
    long e = 0;
    double m = mpz_get_d_2exp(&e, x.get_mpz_t());
    return std::log2(std::fabs(m)) + (double)e;
}
// product of the hook lengths: |lambda|! / f^lambda
static mpz_class hookProduct(const Part &lam) {
    return fact(partitionSize(lam)) / hookDim(lam);
}

TraceCertificate certifyEvenTraces(int n, const std::vector<std::pair<uint64_t, std::map<Part, uint64_t>>> &fields,
                                   const mpz_class &expectedAT) {
    require(n >= 2 && n % 2 == 0, "only even orders");
    require(!fields.empty(), "no fields");
    const int d = n / 2;
    TraceCertificate C;
    C.n = n;
    C.fields = fields.size();
    mpz_class M = 1;
    for (auto &f : fields) {
        require(isPrime(f.first), "invalid prime");
        require(f.second.size() == fields[0].second.size(), "fields with different partitions");
        M *= mpz_class(std::to_string(f.first));
    }
    C.log2Modulus = log2z(M);
    mpz_class fd4 = fact(d) * fact(d) * fact(d) * fact(d), negativeSum = 0, gcd = 0;
    bool allDivisible = true;
    for (auto &kv : fields[0].second) {
        const Part &nu = kv.first;
        std::vector<std::pair<mpz_class, mpz_class>> pairs;
        for (auto &f : fields) {
            auto it = f.second.find(nu);
            require(it != f.second.end(), "partition " + partitionText(nu) + " missing in a field");
            pairs.push_back({mpz_class(std::to_string(f.first)), mpz_class(std::to_string(it->second))});
        }
        Part comp = boxComplement(nu, d, n);
        mpz_class bound = hookProduct(nu) * hookProduct(comp);  // Lemma 3.11
        require(M > 2 * bound, "product of the primes too small for " + partitionText(nu));
        C.log2MaxBound = std::max(C.log2MaxBound, log2z(bound));
        mpz_class t = rawCrt(pairs).first;
        require(abs(t) <= bound, "reconstructed trace above the bound of Lemma 3.11");
        C.values[nu] = t;
        mpz_class w = glDimension(conjugate(nu), n);
        C.weightedSum += w * t;
        if (nu.empty() || nu[0] <= n - 1)  // second formula: nu_1 <= n - 1, weights s_(nu')(1^(n-1))
            C.weightedSum2 += glDimension(conjugate(nu), n - 1) * t;
        if (t < 0) {
            C.negative++;
            negativeSum += w * t;
        }
        if (t == 0)
            C.zero++;
        else if (t % fd4 != 0)
            allDivisible = false;
        mpz_gcd(gcd.get_mpz_t(), gcd.get_mpz_t(), t.get_mpz_t());
    }
    C.traces = C.values.size();
    for (auto &kv : C.values) {
        auto it = C.values.find(boxComplement(kv.first, d, n));
        if (it != C.values.end()) {
            require(it->second == kv.second, "complementary traces differ at " + partitionText(kv.first));
            C.pairsChecked++;
        }
    }
    long half = (long)n * (n - 1) / 2 + d;
    mpz_class expected = fact(n) * fact(n - 1) * expectedAT * (half % 2 ? -1 : 1);
    require(C.weightedSum == expected, "weighted sum differs from Theorem 3.8 with the given AT(n)");
    mpz_class expected2 = fact(d) * fact(d) * fact(n - 1) * expectedAT * (half % 2 ? -1 : 1);
    require(C.weightedSum2 == expected2, "second formula of Theorem 3.8 differs with the given AT(n)");
    C.gcd = gcd;
    C.factorialDividesAll = allDivisible;
    if (allDivisible && gcd != 0) {
        mpz_class q = gcd / fd4;
        int r = 0;
        while (q % 2 == 0)
            q /= 2, r++;
        C.gcdTwoExponentBeyond = q == 1 ? r : -1;
    }
    mpq_class share(negativeSum, C.weightedSum);
    C.negativeShare = share.get_d();
    return C;
}
}  // namespace atblocks
