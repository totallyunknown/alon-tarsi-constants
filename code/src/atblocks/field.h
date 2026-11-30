// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// One prime field of an atblocks calculation: the block traces T_nu modulo p from a kernel output, their
// checks, the weighted sum and the normalized AT residue.
//
// Normalization (Proposition 3.6 and Theorem 3.8 of the paper):
//   reference and odd kernels: AT = (-1)^C(n,2) s sum_nu w_nu T_nu / ((n-1)! * (n! if n even)), with
//     s = (-1)^(n/2) for even n (1 for odd n) and w_nu = dim S_(nu')(Q^m), m = n (even) or n - 1 (odd);
//   even (Jackson) kernel, n = 2d: AT = (-1)^(C(n,2)+d) sum_nu w_nu T_nu / ((d!)^2 (n-1)!), m = n - 1.
// This is AT(n) = (fdels(n) - fdols(n)) / (n-1)! for every n; for even n, L^e_n - L^o_n = n! (n-1)! AT(n).
#include "atblocks/end_types.h"
#include "atblocks/kernel.h"

namespace atblocks {
struct CatalogueEntry {
    mpz_class weight;
    int64_t rank = -1, ambient = -1;  // tower plans only
};
// the expected end types of a plan with their weights
typedef std::map<Part, CatalogueEntry> Catalogue;

// Hodge partner in the n/2 x n box
Part partner(const Part &nu, int n);

// checks of one kernel output against the expected end types; returns T_nu mod p
std::map<Part, uint64_t> validateTraces(const Json &x, int n, const Catalogue &expected, Kernel kind);
// numerator and denominator of AT before reduction modulo p
std::pair<mpz_class, mpz_class> normalized(const std::map<Part, uint64_t> &traces, int n,
                                           const Catalogue &expected, Kernel kind);
// AT residue of a field, checked against the kernel's own AT_residue, coefficient and weighted sums
uint64_t fieldResidue(const Json &x, int n, const Catalogue &expected, Kernel kind);
}  // namespace atblocks
