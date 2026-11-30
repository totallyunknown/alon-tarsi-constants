// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Whole-AT plan of the reference kernel: the recursive invariant bases (one node per partition nu and colour
// content c, rank q = multiplicity of nu in the content), the demanded local rows (a Pieri step removing a
// horizontal strip from one colour per row), and the end types of the block formula with their weights
// dim S_(nu')(Q^m). Plan construction evaluates no AT value; it is integer combinatorics only.
//
// The text written by exportPlan is the input format of the reference kernel and agrees byte for byte with
// the archived inputs/reference-13.plan, reference-13-both.plan and reference-14.plan.
#include "atblocks/basis_plan.h"

namespace atblocks {
struct WholeEnd {
    Part nu;
    mpz_class weight;  // dim S_(nu')(Q^m), Weyl's product; checked against the hook-content formula
    int left, right, dualLeft, dualRight;
};

struct PlanRow {
    int source, mask;
    std::vector<int> targets;
};

struct WholePlan {
    int n = 0;
    bool both = false;  // odd n: also the B direction, as an independent check of the C adjunction
    int m = 0;          // exponent: n for even n, n - 1 for odd n
    std::vector<BasisNode> nodes;
    std::vector<PlanRow> rows;
    std::vector<int> rowRoots;
    std::vector<WholeEnd> ends;
    std::map<std::string, int> families;  // number of root requests per operator family
    double seconds = 0;

    int64_t basisEntries() const;  // sum q * ambient
    int64_t localEntries() const;  // sum over rows and targets of q(source) * q(target)
    int64_t largestRank() const;
    int64_t largestAmbient() const;
};

// make(n, both) of, for 3 <= n <= 15
WholePlan makeWholePlan(int n, bool both);
// the kernel input text (export)
std::string exportPlan(const WholePlan &plan);
}  // namespace atblocks
