// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// The facts about the integer AT(n) that the reconstruction uses, each one a statement proved or cited in the paper
// "The Alon-Tarsi constants of orders 11 to 16":
//   - the divisor of Corollary 2.5 (Theorem 2.4 with Lemma 2.3, and for even n the theorem of Stones and Wanless);
//   - Berndsen's congruence for AT(p+2) modulo p^2 (Berndsen, Thm. 2.25; Table 3 of the paper);
//   - the a priori bound: Lemma 2.6 (Bregman) for n <= 14, Lemma 2.7 for n = 15, 16.
// All comparisons are exact integer inequalities.
#include "core/common.h"

namespace atblocks {
// mu_p(r, k) of Lemma 2.3: the least p-adic valuation of x_1! ... x_k! over x_1 + ... + x_k = r
int factorialMinimum(int r, int k, int p);

// The divisor of AT(n) from Theorem 2.4, applied to J_n - I_n with r = n - 1 for odd n and to J_n with r = n for even
// n, divided by the normalization of Lemma 2.1; for even n combined with the factors t of Stones and Wanless
// (2 <= t <= n - 1, except t = n - 1 when n - 1 is prime). Corollary 2.5 states it for n = 15, 16. The exponents
// (prime, exponent) are returned when asked for.
mpz_class paperDivisor(int n, std::vector<std::pair<int, int>> *exponents = nullptr);

// AT(p + 2) modulo p^2 for an odd prime p, from Berndsen's congruence: p divides AT(p + 2) and
// AT(p + 2)/p = (-1)^((p-1)/2) (1 - sum_(k<p) k!/2^k) mod p.
mpz_class berndsenResidue(int p);

// The a priori bound B_n used for order n: for n <= 14 the integer latinBound(n) >= the bound of Lemma 2.6, for
// n = 15, 16 the bound of Lemma 2.7 (rows split (n-1)/2 + (n+1)/2 for odd n, n/2 + n/2 for even n).
bool exceedsTwiceBound(int n, const mpz_class &D);  // D > 2 B_n
bool withinBound(int n, const mpz_class &x);        // |x| <= B_n
double log2Bound(int n);                            // log2 B_n, for messages only
std::string boundName(int n);                       // "Lemma 2.6 (Bregman)" or "Lemma 2.7 (rows a + b)"
}  // namespace atblocks
