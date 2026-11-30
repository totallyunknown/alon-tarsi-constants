// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Inventory of the recursive invariant-basis nodes of a plan: one node per (nu, content) with rank q =
// multiplicity of nu in the content, children = Pieri predecessors of nu by the last colour with positive
// multiplicity, ambient dimension D = sum of the children's ranks. Node numbers follow the insertion order
// of the original planner, so that exported plans agree with the archived ones.
#include "atblocks/end_types.h"

namespace atblocks {
typedef std::vector<int> Content;

struct BasisNode {
    Part nu;
    Content content;
    int64_t q = 0;        // rank: dimension of the invariant space
    int64_t ambient = 1;  // sum of the ranks of the children (1 for a single colour)
    std::vector<int> children;
};

struct BasisPlan {
    Multiplicities mult;
    std::vector<BasisNode> nodes;
    std::map<std::pair<Part, Content>, int> ids;
    explicit BasisPlan(int width) : mult(width) {}
    // the node (nu, content) with all its descendants; returns its number
    int add(const Part &nu, const Content &content);
};

// Target(n, local): the basis nodes requested by the four operator families of order n (B; and C, A, D
// for odd n) at their start, or at every stage of the Pieri chain (allLocal, descendants with future
// functionals only), with the planner's cost inventory.
struct BasisInventory {
    int n = 0;
    bool allLocal = false;
    size_t nodes = 0, roots = 0;
    int64_t basisEntries = 0, largestBasisEntries = 0, largestAmbient = 0, largestRank = 0;
    int64_t orthogonalizationUpdates = 0, diagonalUpdates = 0;  // nodes with a nontrivial colour group
    double seconds = 0;
};
BasisInventory basisTarget(int n, bool allLocal);
}  // namespace atblocks
