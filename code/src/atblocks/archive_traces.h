// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// The archived per-type residues of AT(13) .. AT(16) (evidence/nN/pP.json.gz of the archive directory):
// block traces T_nu mod p of every field and, for 16, the per-orbit records of the J kernel (rank, ambient,
// candidates, passes, projector queries and dot terms, pivot indices, phase times). Used to check a packet
// or target run against the archive.
#include "atblocks/field.h"

namespace atblocks {
struct ArchivedField {
    uint64_t prime = 0;
    std::map<Part, uint64_t> traces;
    std::map<Part, Json> orbits;  // n = 16: orbit representative -> record (with pivots)
};
// the fields of order n in schedule order: primary primes, then the control prime (evidence/index.json)
std::vector<uint64_t> archivedPrimes(const std::string &archive, int n);
bool archivedFieldExists(const std::string &archive, int n, uint64_t prime);
ArchivedField readArchivedField(const std::string &archive, int n, uint64_t prime, bool orbits = true);

// comparison of freshly computed traces and orbit records with the archive
struct ArchiveComparison {
    size_t traces = 0, tracesEqual = 0, orbits = 0, orbitsEqual = 0;
    std::vector<std::string> differences;
    std::vector<std::string> work;  // work counters and times beside the archived ones (not compared)
    bool equal() const { return tracesEqual == traces && orbitsEqual == orbits; }
};
ArchiveComparison compareWithArchive(const ArchivedField &a, const std::map<Part, uint64_t> &traces,
                                     const std::map<Part, Json> &orbits);
}  // namespace atblocks
