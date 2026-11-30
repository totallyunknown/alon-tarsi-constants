// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// The residue data of the repository (directory residues/), small enough to be checked without the kernels:
//   at-residues.json   for every order n = 11, ..., 16 the list of [p, AT(n) mod p] of every computed field;
//   traces/nN.tsv.gz   tab-separated: a header line "nu" followed by the primes of these fields, then one line per
//                      partition nu of the plan of order n with the residues T_nu mod p in the same order.
// For n <= 14 the traces are those of the reference kernel (Proposition 3.6 for odd n, first formula of Theorem 3.8
// for even n), for n = 15 those of the odd kernel, for n = 16 those of the even kernel (second formula of Theorem
// 3.8, with the complements of n columns that its traces need).
#include "atblocks/calculator.h"
#include "atblocks/verify.h"

namespace atblocks {
typedef std::vector<std::pair<uint64_t, std::map<Part, uint64_t>>> TraceFields;

// the kernel whose traces the data of order n holds, and the partitions and weights of its plan, from the planner
// (the weights checked against the hook-content formula)
Kernel kernelOfOrder(int n);
Catalogue planCatalogue(int n);

// [p, AT(n) mod p] of every field of order n, in the order of at-residues.json
std::vector<std::pair<uint64_t, uint64_t>> readAtResidues(const std::string &dir, int n);
// T_nu mod p of every field of order n, in the order of the header of traces/nN.tsv.gz
TraceFields readTraceResidues(const std::string &dir, int n);
// writes traces/nN.tsv.gz (gzip without time stamp, partitions in lexicographic order)
void writeTraceResidues(const std::string &dir, int n, const TraceFields &fields);

// The check of the residue data of order n without kernels: the partitions of every field against the planner,
// canonical residues, equal traces of complementary partitions for even n, the normalised weighted sum of every field
// against at-residues.json, and the reconstruction of Section 4.2 of the paper (crt.h).
VerifyOrder verifyResidues(const std::string &dir, int n);
}  // namespace atblocks
