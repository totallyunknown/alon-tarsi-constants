// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Exact modular arithmetic on integers: primality of word-sized numbers, inverses and canonical residues.
#include "core/common.h"

// trial division; for the field primes of the atblocks schedules (below 2^31)
bool isPrime(uint64_t p);
// deterministic Miller-Rabin with the bases 2, 3, ..., 37 (correct for every p < 3.3 * 10^24, so for all
// 64-bit numbers)
bool isPrime64(uint64_t p);
// the `count` largest primes <= start, in decreasing order
std::vector<uint64_t> primesBelow(uint64_t start, int count);
// b^e mod m
mpz_class powMod(const mpz_class &b, const mpz_class &e, const mpz_class &m);
// a^-1 mod m; throws if gcd(a, m) != 1
mpz_class invMod(const mpz_class &a, const mpz_class &m);
// the residue of a in [0, m)
mpz_class modNonneg(const mpz_class &a, const mpz_class &m);
