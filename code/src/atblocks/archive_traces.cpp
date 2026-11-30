// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Archived per-type residues of the atblocks runs (see archive_traces.h).
#include "atblocks/archive_traces.h"
#include <sys/stat.h>

namespace atblocks {
namespace {
std::string modulePath(const std::string &archive, int n, uint64_t prime) {
    return archive + "/evidence/n" + std::to_string(n) + "/p" + std::to_string(prime) + ".json.gz";
}
}  // namespace

std::vector<uint64_t> archivedPrimes(const std::string &archive, int n) {
    Json index = readJson(archive + "/evidence/index.json");
    const Json &item = index[std::to_string(n)];
    std::vector<uint64_t> primes;
    const Json &pp = item["primary_primes"];
    for (size_t k = 0; k < pp.size(); k++)
        primes.push_back((uint64_t)pp.intAt(k));
    primes.push_back((uint64_t)item["control_prime"].integer());
    return primes;
}

bool archivedFieldExists(const std::string &archive, int n, uint64_t prime) {
    struct stat st;
    return stat(modulePath(archive, n, prime).c_str(), &st) == 0;
}

ArchivedField readArchivedField(const std::string &archive, int n, uint64_t prime, bool orbits) {
    Json x = readJson(modulePath(archive, n, prime));
    ArchivedField f;
    f.prime = (uint64_t)x["prime"].integer();
    if (f.prime != prime)
        throw std::runtime_error("atblocks archive: wrong prime in " + modulePath(archive, n, prime));
    // the reference modules of 13 and 14 carry no shape_bits: 4 bits per part
    int bits = x.has("shape_bits") ? (int)x["shape_bits"].integer() : n <= 14 ? 4 : 5;
    const Json &blocks = x["blocks"];
    for (size_t i = 0; i < blocks.size(); i++) {
        const Json &b = blocks.at(i);
        f.traces[unpack((uint64_t)b["nu"].integer(), bits)] = (uint64_t)b["trace"].integer();
    }
    if (orbits && x.has("orbits")) {
        const Json &o = x["orbits"];
        for (size_t i = 0; i < o.size(); i++)
            f.orbits[unpack((uint64_t)o.at(i)["nu"].integer(), 5)] = o.at(i);
    }
    return f;
}

ArchiveComparison compareWithArchive(const ArchivedField &a, const std::map<Part, uint64_t> &traces,
                                     const std::map<Part, Json> &orbits) {
    ArchiveComparison c;
    for (auto &kv : traces) {
        c.traces++;
        auto it = a.traces.find(kv.first);
        if (it != a.traces.end() && it->second == kv.second)
            c.tracesEqual++;
        else
            c.differences.push_back(
                "trace " + partitionText(kv.first) + ": " + std::to_string(kv.second) + " vs archive " +
                (it == a.traces.end() ? std::string("missing") : std::to_string(it->second)));
    }
    // the results of an orbit record; the work counters (queries, scalar-product terms) depend on what the
    // packet shared with other orbits (projector caches), the phase times on the machine
    const char *keys[] = {"trace", "rank", "ambient", "candidates", "passes", "pivots"};
    for (auto &kv : orbits) {
        c.orbits++;
        auto it = a.orbits.find(kv.first);
        if (it == a.orbits.end()) {
            c.differences.push_back("orbit " + partitionText(kv.first) + ": missing in the archive");
            continue;
        }
        bool same = true;
        for (const char *k : keys) {
            const Json *x = kv.second.find(k), *y = it->second.find(k);
            if (!x || !y || *x != *y) {
                same = false;
                c.differences.push_back("orbit " + partitionText(kv.first) + ": " + k + " differs");
            }
        }
        c.orbitsEqual += same;
        for (const char *k : {"queries", "projector_dot_terms"}) {
            const Json *x = kv.second.find(k), *y = it->second.find(k);
            if (x && y)
                c.work.push_back("orbit " + partitionText(kv.first) + ": " + k + " " + jsonText(*x) +
                                 " (archive " + jsonText(*y) + ")");
        }
    }
    return c;
}
}  // namespace atblocks
