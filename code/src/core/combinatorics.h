// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
#include "core/common.h"

// Shared combinatorics: partitions, factorials, hook length dimensions, and the wall clock.
// A partition is a weakly decreasing list of positive parts.
using Partition = std::vector<int>;

// m! as an exact integer
mpz_class fact(int x);

// All partitions of m with parts in [minPart, maxPart] and at most maxParts parts (maxParts < 0: no
// bound), in reverse lexicographic order (largest first part first). partitions(0, ...) = {()}.
std::vector<Partition> partitions(int m, int maxPart, int maxParts = -1, int minPart = 1);

// sum of the parts
int partitionSize(const Partition &lam);
// conjugate partition (transposed Young diagram)
Partition conjugate(const Partition &lam);
// text form "(a,b,c)"
std::string partitionText(const Partition &lam);
// short alias of partitionText
inline std::string pstr(const Partition &lam) {
    return partitionText(lam);
}
// number of standard Young tableaux of shape lam (hook length formula)
mpz_class hookDim(const Partition &lam);
// z_theta = prod_k m_k! k^(m_k), the order of the centralizer of a permutation of cycle type theta
mpz_class centralizer(const Partition &theta);
// dim of the GL_d representation S_lam(Q^d): Weyl's product prod_(i<j) (lam_i - lam_j + j - i) / (j - i)
mpz_class glDimension(const Partition &lam, int d);
// the same dimension by the hook-content formula prod (d + content) / hook (an independent check)
mpz_class glDimensionHookContent(const Partition &lam, int d);
// rotated complement of nu in the box of d rows and m columns: (m - nu_d, ..., m - nu_1), zeros dropped
Partition boxComplement(const Partition &nu, int d, int m);

// wall clock in seconds (steady clock); differences give run times
double nowSeconds();
