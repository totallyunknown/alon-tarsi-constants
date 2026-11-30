// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Exact reconstruction of the single block traces T_nu of even order n from their residues (Section 6 of the paper).
//
// T_nu is an integer (Lemma 3.10) with |T_nu| <= H_nu H_(nu^c) (Lemma 3.11), where H is the hook product and nu^c the
// complement of nu in the n/2 x n box. If the product M of the primes exceeds 2 H_nu H_(nu^c), the symmetric CRT
// representative is T_nu. The weighted sum of the reconstructed traces is compared exactly with the first formula of
// Theorem 3.8: sum_nu s_(nu')(1^n) T_nu = (-1)^(C(n,2) + n/2) n! (n-1)! AT(n), and with the second formula:
// sum_(nu_1 <= n-1) s_(nu')(1^(n-1)) T_nu = (-1)^(C(n,2) + n/2) (n/2)!^2 (n-1)! AT(n).
#include "atblocks/end_types.h"

namespace atblocks {
struct TraceCertificate {
    int n = 0;
    size_t fields = 0, traces = 0, negative = 0, zero = 0, pairsChecked = 0;
    double log2Modulus = 0, log2MaxBound = 0;  // log2 M and log2 of the largest H_nu H_(nu^c)
    double negativeShare = 0;                  // sum of the negative terms w_nu T_nu divided by the whole sum
    mpz_class weightedSum, weightedSum2, gcd;  // first and second formula of Theorem 3.8
    int gcdTwoExponentBeyond = -1;  // r with gcd = 2^r (d!)^4 when gcd / (d!)^4 is a power of 2, else -1
    bool factorialDividesAll = false;  // (d!)^4 divides every T_nu
    std::map<Part, mpz_class> values;
};
// fields: (prime, T_nu mod prime) of one order; every field must contain the same partitions. Throws if the
// reconstruction is not unique, complementary traces differ, or the weighted sum differs from expectedAT.
TraceCertificate certifyEvenTraces(int n, const std::vector<std::pair<uint64_t, std::map<Part, uint64_t>>> &fields,
                                   const mpz_class &expectedAT);
}  // namespace atblocks
