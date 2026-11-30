// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Folded uniform tower: the plan of the optimized odd and even kernels. Every basis has uniform colour
// content (t, ..., t) and every local row removes one box from each colour; a "whole operator" is the image
// of a full rectangle (d x t), built by folding its last colour through the local rows ("composed" blocks).
// The odd kernel uses the full tower, restricted to batches of end types; the even kernel uses the Jackson
// restriction: m = n - 1, end types of h_d[h_d] in d x (n - 1), plus their Hodge partners as zero-weight
// helpers.
//
// The exported text agrees byte for byte with the archived inputs/even-{8,12,14}/plan.txt and odd-13.plan.
#include "atblocks/basis_plan.h"
#include "atblocks/field.h"

namespace atblocks {
struct TowerRow {
    int source = 0, mask = 0;
    std::vector<int> children, targets;
};
struct TowerEnd {
    Part nu;
    mpz_class weight;
    int left, right, dualLeft, dualRight;
    bool contributes = true;  // even kernel: false for a zero-weight Hodge helper
};
struct TowerPlan {
    int n = 0;
    bool jackson = false;
    std::vector<BasisNode> nodes;
    std::vector<TowerRow> rows;
    std::set<int> full;  // nodes with a canonical basis
    std::vector<TowerEnd> end;
    std::set<std::pair<int, bool>> wholes;                   // (node, hole)
    std::set<std::tuple<int, int, bool>> composed;           // (row, target, hole)
    std::map<std::pair<int, bool>, std::vector<int>> folds;  // (node, hole) -> rows
    double seconds = 0;
};

TowerPlan fullTower(int n);
// even n: the Jackson restriction (restricted_plan)
TowerPlan restrictedPlan(const TowerPlan &old);
// odd n: the dependency closure of a batch of end types (subset)
TowerPlan oddSubset(const TowerPlan &p, const std::vector<int> &endIds);
// kernel input; header "ATBLOCKS_SHAPE5_V1" (odd) or the Jackson header with component flag (even)
std::string exportTower(const TowerPlan &p, int jacksonComponent = -1);
// end types with weight, rank and ambient dimension of the left node (for validation)
Catalogue towerCatalogue(const TowerPlan &p);

// Named arrays of a tower plan before release (inventory, subset payload): entries of the full
// bases (q D), local rows (q(source) sum q(target)), whole operators (q^2) and composed blocks; for the
// Jackson restriction also the Hodge orbits nu <= nu* and their ranks. Not the kernel's RSS: factors,
// projector queries, conversions and workspace come on top.
struct TowerInventory {
    size_t contributing = 0, helpers = 0, orbits = 0;
    int64_t maxOrbitRank = 0;
    mpz_class basisEntries, localEntries, wholeEntries, composedEntries, payloadBytes, orbitRankCubes;
    std::map<int, std::array<int64_t, 3>> byDepth;  // colours -> nodes, basis entries, largest rank
};
TowerInventory towerInventory(const TowerPlan &p);
}  // namespace atblocks
