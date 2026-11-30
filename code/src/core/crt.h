// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// The Bregman bound of Lemma 2.6 of the paper as a certified integer, for the reconstruction of AT(n) by the Chinese
// remainder theorem (src/atblocks/crt.h).
#include "core/common.h"

namespace crt {
// Bregman bound, normalized: |AT(n)| <= B_n / (n! (n-1)!) with B_n = prod_(k=1..n) (k!)^(n/k), for both
// parities (Lemma 2.6 of the paper; for odd n the factor n! of B_n cancels). log2LatinBound is a
// certified rational upper bound of log2 of the right side (integer bit lengths of 64th powers, no floating
// point), latinBound = 2^ceil(log2LatinBound) - 1.
mpq_class log2LatinBound(int n);
mpz_class latinBound(int n);
}  // namespace crt
