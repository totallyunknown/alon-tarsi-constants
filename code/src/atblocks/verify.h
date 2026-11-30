// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Verification of the archived atblocks results AT(13) .. AT(16) without native arithmetic: package
// checksums, original decompressed module hashes, complete block coverage, independent hook-content weights,
// Hodge pairs, AT(16) orbit ranks and pivot indices, normalization of every field, the reconstruction of the
// paper (crt.h) and the control field, when the archive has one.
//
// The archive directory holds MANIFEST.json, evidence/ and inputs/ (see README.md). For 13 and 14 the catalogue of end types comes from the C++ planner
// (makeWholePlan), which must reproduce the archived inputs/reference-N.plan byte for byte; for 15 and 16
// from inputs/catalogue-N.json.gz.
#include "atblocks/crt.h"
#include "atblocks/field.h"

namespace atblocks {
struct VerifyOrder {
    int n = 0;
    mpz_class at;
    size_t types = 0, fields = 0;
    std::vector<std::string> checks;
    std::vector<std::pair<uint64_t, uint64_t>> residues;
    double seconds = 0;
};
struct PackageCheck {
    size_t files = 0, present = 0, missing = 0;
};

// the archive has its evidence index
bool archiveExists(const std::string &archive);
// every file listed in MANIFEST.json that is present must match its SHA-256; missing files are counted
PackageCheck verifyPackage(const std::string &archive);
// plans: also recompute the plan with the C++ planner and compare it with the archived one (13, 14: the
// reference plan text; 15, 16: every node, row and operator of the tower catalogue, about a minute for 16)
VerifyOrder verifyOrder(const std::string &archive, int n, bool plans = true);
// The block traces of one field of the even kernel against the archived inputs/even-N/reference.json. Returns the number of traces compared, or -1 if the archive has no reference
// for n and this prime; `equal` tells whether all compared traces agree.
long compareArchivedEvenTraces(const std::string &archive, int n, uint64_t prime,
                               const std::map<Part, uint64_t> &traces, bool &equal);
}  // namespace atblocks
