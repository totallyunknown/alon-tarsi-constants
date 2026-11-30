// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Exact modular arithmetic (see modular.h).
#include "core/modular.h"

bool isPrime(uint64_t p) {
    if (p < 2)
        return false;
    if (p % 2 == 0)
        return p == 2;
    for (uint64_t d = 3; d * d <= p; d += 2)
        if (p % d == 0)
            return false;
    return true;
}

static uint64_t mulMod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((unsigned __int128)a * b % m);
}
static uint64_t powMod64(uint64_t b, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    b %= m;
    while (e) {
        if (e & 1)
            r = mulMod64(r, b, m);
        b = mulMod64(b, b, m);
        e >>= 1;
    }
    return r;
}

bool isPrime64(uint64_t n) {
    static const uint64_t bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    if (n < 2)
        return false;
    for (uint64_t q : bases)
        if (n % q == 0)
            return n == q;
    uint64_t d = n - 1;
    int s = 0;
    while (!(d & 1)) {
        d >>= 1;
        s++;
    }
    for (uint64_t a : bases) {
        uint64_t x = powMod64(a, d, n);
        if (x == 1 || x == n - 1)
            continue;
        bool composite = true;
        for (int i = 1; i < s && composite; i++) {
            x = mulMod64(x, x, n);
            composite = x != n - 1;
        }
        if (composite)
            return false;
    }
    return true;
}

std::vector<uint64_t> primesBelow(uint64_t start, int count) {
    std::vector<uint64_t> out;
    for (uint64_t c = start | 1; (int)out.size() < count; c -= 2) {
        if (c > start)
            continue;
        if (c < 3)
            throw std::runtime_error("primesBelow: not enough primes");
        if (isPrime64(c))
            out.push_back(c);
    }
    return out;
}

mpz_class powMod(const mpz_class &b, const mpz_class &e, const mpz_class &m) {
    mpz_class r;
    mpz_powm(r.get_mpz_t(), b.get_mpz_t(), e.get_mpz_t(), m.get_mpz_t());
    return r;
}

mpz_class invMod(const mpz_class &a, const mpz_class &m) {
    mpz_class r, am = modNonneg(a, m);
    if (!mpz_invert(r.get_mpz_t(), am.get_mpz_t(), m.get_mpz_t()))
        throw std::runtime_error("invMod: not invertible");
    return r;
}

mpz_class modNonneg(const mpz_class &a, const mpz_class &m) {
    mpz_class r;
    mpz_fdiv_r(r.get_mpz_t(), a.get_mpz_t(), m.get_mpz_t());
    return r;
}
