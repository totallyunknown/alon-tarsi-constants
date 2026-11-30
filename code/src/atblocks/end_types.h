// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Integer symmetric functions of the atblocks plans: the multiplicities of the colour-fixed invariant spaces,
// the end types of the block formula and their weights, and the packed shape codes of the kernel inputs.
// The plethysm arithmetic itself is laws/plethysm.
#include "laws/plethysm.h"

namespace atblocks {
typedef Partition Part;  // ordered lexicographically
typedef plethysm::Coefficient Big;

// Multiplicities of the colour-fixed invariant spaces: content (t_1, ..., t_d) -> {nu: dim}, the Schur
// coefficients of prod over runs of equal t of h_run[h_t] in d variables and `width` columns (cached).
class Multiplicities {
  public:
    explicit Multiplicities(int width) : width_(width) {}
    const std::map<Part, Big> &of(const std::vector<int> &content);
    int64_t get(const Part &nu, const std::vector<int> &content);

  private:
    int width_;
    std::map<std::vector<int>, std::map<Part, Big>> cache_;
};

struct EndType {
    Part nu;
    Big p, q;  // multiplicities in h_a[h_b] and h_b[h_a]
};
// end types of the block formula: nu with at most a rows in both h_a[h_b] and h_b[h_a] (b rows, width m),
// sorted decreasing
std::vector<EndType> blockTypes(int a, int b, int m);

// weight w_nu = dim S_(nu')(Q^m) of an end type, by Weyl's product
mpz_class endWeight(const Part &nu, int m);
// the same by the hook-content formula, the independent check of planner and archive weights
mpz_class endWeightHookContent(const Part &nu, int m);

// packed partition, `bits` bits per part (4 for the reference plans, 5 for the tower plans)
uint64_t pack(const Part &nu, int bits = 4);
Part unpack(uint64_t code, int bits);
}  // namespace atblocks
