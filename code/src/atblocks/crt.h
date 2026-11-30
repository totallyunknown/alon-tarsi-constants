// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Exact reconstruction of AT(n) from its residues modulo primes by the Chinese remainder theorem, as in Section 4.2 of
// the paper. All decisions use exact integer inequalities.
//
// If d divides AT(n), |AT(n)| <= B and the moduli for AT(n)/d have product M with d M > 2 B, then AT(n)/d is the
// unique integer in (-M/2, M/2] with the given residues:
//   n <= 14   d = 1, B the bound of Lemma 2.6, primes below 2^31;
//   n = 15    d of Corollary 2.5, B of Lemma 2.7 (rows 7 + 8), primes below 2^16, and the modulus 13^2 with AT(15)
//             mod 13^2 from Berndsen's congruence;
//   n = 16    d of Corollary 2.5, B of Lemma 2.7 (rows 8 + 8), primes below 2^16.
// The schedule takes as many primes from the top of the range as this inequality needs (the primary fields) and the
// next prime as control field: the reconstructed integer must have the residue computed there. The control field is an
// additional error check and not part of the uniqueness argument; it is optional in reconstruct(), since the original
// computation of AT(14) consists of the nine primary fields only.
#include "atblocks/paper_inputs.h"

namespace atblocks {
struct FieldSchedule {
    std::vector<uint64_t> primary;
    uint64_t control = 0;
};
// primary fields and control field of order n
FieldSchedule fieldSchedule(int n);

struct Reconstruction {
    mpz_class at, modulus, divisor = 1;  // AT(n)/divisor was reconstructed modulo modulus
    uint64_t control = 0;                // the control field that was compared, 0 if none was given
    std::vector<std::string> checks;     // human-readable list of the passed checks
};
// pairs: (p, AT(n) mod p) for all primary fields of the schedule and optionally its control field, in any order
Reconstruction reconstruct(int n, const std::vector<std::pair<uint64_t, uint64_t>> &pairs);

// symmetric CRT by the explicit idempotent sum: the integer in (-M/2, M/2] with the given residues, and M; the moduli
// must be pairwise coprime
std::pair<mpz_class, mpz_class> rawCrt(const std::vector<std::pair<mpz_class, mpz_class>> &pairs);
}  // namespace atblocks
