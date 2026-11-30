// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Divisor, congruence and bounds of the paper (see paper_inputs.h).
#include "atblocks/paper_inputs.h"
#include "core/combinatorics.h"
#include "core/crt.h"
#include "core/modular.h"
#include <cmath>

namespace atblocks {
namespace {
int vpFactorial(int n, int p) {
    int a = 0;
    while (n) {
        n /= p;
        a += n;
    }
    return a;
}
int vp(int x, int p) {
    int a = 0;
    while (x % p == 0) {
        x /= p;
        a++;
    }
    return a;
}
// beta(s, r) = prod_(i=1..s) (r+i-1)!/(i-1)! of Lemma 2.7
mpz_class beta(int s, int r) {
    mpz_class b = 1;
    for (int i = 1; i <= s; i++)
        b *= fact(r + i - 1) / fact(i - 1);
    return b;
}
double log2Of(const mpz_class &x) {
    long e;
    double m = mpz_get_d_2exp(&e, x.get_mpz_t());
    return std::log2(std::fabs(m)) + (double)e;
}
void requireOrder(int n) {
    if (n < 3 || n > 16)
        throw std::runtime_error("atblocks: supported orders 3..16");
}
}  // namespace

int factorialMinimum(int r, int k, int p) {
    int a = 0;
    for (long power = p; power <= r + k - 1; power *= p)
        a += std::max((int)((r + k - 1) / power) - k + 1, 0);
    return a;
}

mpz_class paperDivisor(int n, std::vector<std::pair<int, int>> *exponents) {
    requireOrder(n);
    const bool even = n % 2 == 0;
    const int r = even ? n : n - 1;
    mpz_class d = 1;
    for (int p = 2; p <= n; p++) {
        if (!isPrime((uint64_t)p))
            continue;
        // Theorem 2.4 for the n x n matrix M (M! = 1), then Lemma 2.1: c = +-(n-1)! AT or +-n!(n-1)! AT
        int e = 0;
        for (int j = 1; j <= n; j++)
            e += factorialMinimum(r, j, p);
        e -= vpFactorial(n - 1, p) + (even ? vpFactorial(n, p) : 0);
        e = std::max(e, 0);
        if (even) {  // Stones and Wanless: t | AT(n) for 2 <= t <= n - 1, except t = n - 1 prime
            for (int t = 2; t <= n - 1; t++)
                if (!(t == n - 1 && isPrime((uint64_t)t)))
                    e = std::max(e, vp(t, p));
        }
        if (e == 0)
            continue;
        if (exponents)
            exponents->push_back({p, e});
        mpz_class power;
        mpz_ui_pow_ui(power.get_mpz_t(), (unsigned long)p, (unsigned long)e);
        d *= power;
    }
    return d;
}

mpz_class berndsenResidue(int p) {
    if (p < 3 || !isPrime((uint64_t)p))
        throw std::runtime_error("atblocks: Berndsen's congruence needs an odd prime");
    mpz_class P = p, s = 0, f = 1, inverse2 = invMod(mpz_class(2), P), power = 1;
    for (int k = 0; k < p; k++) {  // s = sum_(k<p) k!/2^k mod p
        s += f * power;
        f *= k + 1;
        power = modNonneg(power * inverse2, P);
    }
    int sign = ((p - 1) / 2) % 2 ? -1 : 1;
    return P * modNonneg(sign * (1 - s), P);  // AT(p+2) mod p^2
}

bool exceedsTwiceBound(int n, const mpz_class &D) {
    requireOrder(n);
    if (n <= 14)
        return D > 2 * crt::latinBound(n);
    if (n % 2 == 0)  // B = beta(n/2, n) / (n! (n-1)!)
        return D * fact(n) * fact(n - 1) > 2 * beta(n / 2, n);
    // B = sqrt(beta(a, n-1) beta(a+1, n-1)) / (n-1)!, a = (n-1)/2
    int a = (n - 1) / 2;
    mpz_class lhs = D * fact(n - 1);
    return D > 0 && lhs * lhs > 4 * beta(a, n - 1) * beta(a + 1, n - 1);
}

bool withinBound(int n, const mpz_class &x) {
    requireOrder(n);
    mpz_class y = abs(x);
    if (n <= 14)
        return y <= crt::latinBound(n);
    if (n % 2 == 0)
        return y * fact(n) * fact(n - 1) <= beta(n / 2, n);
    int a = (n - 1) / 2;
    mpz_class lhs = y * fact(n - 1);
    return lhs * lhs <= beta(a, n - 1) * beta(a + 1, n - 1);
}

double log2Bound(int n) {
    requireOrder(n);
    if (n <= 14)
        return log2Of(crt::latinBound(n));
    if (n % 2 == 0)
        return log2Of(beta(n / 2, n)) - log2Of(fact(n) * fact(n - 1));
    int a = (n - 1) / 2;
    return 0.5 * (log2Of(beta(a, n - 1)) + log2Of(beta(a + 1, n - 1))) - log2Of(fact(n - 1));
}

std::string boundName(int n) {
    if (n <= 14)
        return "Lemma 2.6 (Bregman)";
    int a = n / 2, b = n - n / 2;
    return "Lemma 2.7 (rows " + std::to_string(a) + " + " + std::to_string(b) + ")";
}
}  // namespace atblocks
