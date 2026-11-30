// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Plethysms h_outer[h_inner] in the Schur basis, restricted to a rectangle of `height` rows and `width`
// columns, with exact integer coefficients, and Pieri predecessors.
//
// A Schur function s_nu in `height` variables is stored by its beta set {nu_i + height - 1 - i}, a bit mask
// over 0 .. height + width - 1. Multiplication by the power sum p_r moves one bead r steps up (Murnaghan-
// Nakayama: sign (-1)^(beads passed)); a bead leaving the rectangle gives 0, which is exact because the
// partitions outside the rectangle span an ideal. Newton's recurrence
//   outer * h_outer[f] = sum_(l=1..outer) p_l[f] h_(outer-l)[f],
//   inner! h_inner = sum_(rho |- inner) (inner! / z_rho) p_rho
// gives the plethysm; every division is checked to be exact and every coefficient positive. Coefficients are
// __int128 with overflow checks.
#include "core/combinatorics.h"

namespace plethysm {
typedef __int128 Coefficient;
typedef std::unordered_map<uint32_t, Coefficient> BetaVector;  // beta set -> coefficient

struct Rectangle {
    int height, width, top;  // top = height + width - 1 < 32
    Rectangle(int h, int w);
    // the beta set of the empty partition
    uint32_t empty() const { return (uint32_t)((1ull << height) - 1); }
    // p_length * v, diagrams outside the rectangle dropped
    BetaVector powerSum(const BetaVector &v, int length) const;
};

// initial * h_outer[h_inner] (initial = 1 if null)
BetaVector symmetricPower(const Rectangle &ring, int outer, int inner, const BetaVector *initial = nullptr);
// partition <-> beta set in `height` variables
Partition fromBeta(uint32_t beta, int height);
uint32_t toBeta(const Partition &nu, int height);

// Schur coefficients of h_outer[h_inner] in `height` variables inside `width` columns
std::map<Partition, Coefficient> expand(int outer, int inner, int height, int width);

// all lambda such that mu / lambda is a horizontal strip of `strip` boxes (cached)
const std::vector<Partition> &pieriPredecessors(const Partition &mu, int strip);

// decimal text of a coefficient
std::string coefficientText(Coefficient v);
}  // namespace plethysm
