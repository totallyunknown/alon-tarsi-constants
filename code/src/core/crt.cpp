// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Certified Bregman bound (see crt.h).
#include "core/crt.h"
#include "core/combinatorics.h"

namespace crt {
static size_t bitLength(const mpz_class &x) {
    return x == 0 ? 0 : mpz_sizeinbase(x.get_mpz_t(), 2);
}
static mpz_class pow64(const mpz_class &x) {
    mpz_class r;
    mpz_pow_ui(r.get_mpz_t(), x.get_mpz_t(), 64);
    return r;
}

mpq_class log2LatinBound(int n) {
    // log2(k!) < bitLength((k!)^64) / 64 and log2(n!(n-1)!) >= (bitLength((n!(n-1)!)^64) - 1) / 64
    mpq_class upper = 0;
    for (int k = 1; k <= n; k++)
        upper += mpq_class(mpz_class((unsigned long)(n * bitLength(pow64(fact(k))))), mpz_class(64 * k));
    mpz_class norm = fact(n) * fact(n - 1);
    upper -= mpq_class(mpz_class((unsigned long)(bitLength(pow64(norm)) - 1)), 64);
    upper.canonicalize();
    return upper;
}

mpz_class latinBound(int n) {
    mpq_class b = log2LatinBound(n);
    mpz_class e;
    mpz_cdiv_q(e.get_mpz_t(), b.get_num().get_mpz_t(), b.get_den().get_mpz_t());
    mpz_class r = 1;
    r <<= (mp_bitcnt_t)e.get_ui();
    return r - 1;
}
}  // namespace crt
