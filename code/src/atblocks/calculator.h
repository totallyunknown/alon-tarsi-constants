// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// The atblocks AT calculator: plan, one kernel run per field, validation and normalization of every field,
// exact CRT, for the reference kernel (n = 3..14) and, for single-field controls, the odd and even kernels
// (see tower_plan.h).
//
//   plan     integer symmetric functions: multiplicities of the colour-fixed invariant spaces (Newton
//            recurrence for h_a[h_b] in a rectangle), Pieri predecessors, end types and Weyl weights;
//   kernel   linear algebra modulo p: recursive invariant bases (projector columns, Gram-orthogonal),
//            local Pieri rows between bases, end blocks Theta_nu (even n) or A, B, C, D (odd n) and their
//            traces T_nu; binary64 BLAS for bounded exact integer products (exactness.h);
//   whole    AT = sign sum_nu w_nu T_nu / normalization, modulo each field;
//   CRT      exact reconstruction as in Section 4.2 of the paper (crt.h).
// Nothing enumerates Latin squares; the size of the computation is the rank of the invariant bases.
#include "atblocks/crt.h"
#include "atblocks/tower_plan.h"
#include "atblocks/whole_plan.h"

namespace atblocks {
struct FieldResult {
    uint64_t prime = 0, residue = 0;
    double seconds = 0;
    std::map<std::string, double> stats;  // kernel counters: basis_seconds, blas_calls, peak_rss_bytes, ...
    std::map<Part, uint64_t> traces;
};

struct CalcOptions {
    RunOptions run;
    Kernel kind = Kernel::Reference;
    uint64_t prime = 0;  // nonzero: this field only (no integer claim)
    bool keep = false;   // keep the work directory
};

struct CalcResult {
    int n = 0;
    Kernel kind = Kernel::Reference;
    WholePlan plan;     // reference kernel
    TowerPlan tower;    // odd and even kernels (full tower, Jackson-restricted for even n)
    size_t groups = 1;  // kernel processes per field (odd kernel: batches of at most 256 end types)
    Catalogue catalogue;
    std::vector<FieldResult> fields;
    bool integer = false;  // all fields of the schedule were computed and reconstructed
    Reconstruction crt;
    std::string workDir;
    double planSeconds = 0, kernelSeconds = 0;
};

// catalogue of the reference kernel: end types and their weights from the plan (Weyl), checked against the
// hook-content formula
Catalogue referenceCatalogue(const WholePlan &plan);
CalcResult calculate(int n, const CalcOptions &o);
}  // namespace atblocks
