// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Runs of the optimized atblocks kernels in packets, for the odd kernel (odd n, AT(15) in its production
// batches) and the even Jackson kernel (even n; AT(16) in Hodge-orbit packets).
//
// A run works in a run directory (receipts.h): every job is planned (packet_plan.h), launched as a kernel
// process, receipted and absorbed (validateTraces: coverage, Hodge pairs, orbit ranks and pivots, Jackson
// metadata). Jobs stopped for a resource reason are split in halves; --max-new-jobs pauses the run after
// that many new kernel processes, and the same command with --resume continues it. A complete field is
// normalized (field.h) and written as module-PRIME.json; all fields of the schedule are reconstructed by the
// exact CRT (crt.h). A target run computes only the jobs of the given end types (n = 16: their Hodge orbits
// with the zero-weight partner as helper), which is not a field residue.
#include "atblocks/crt.h"
#include "atblocks/receipts.h"

namespace atblocks {
struct PacketOptions {
    int n = 0;
    Kernel kind = Kernel::Odd;
    uint64_t prime = 0;         // nonzero: this field only
    int batchSize = 256;        // orbits (16) or end types (odd) per job
    long maxNewJobs = -1;       // pause after this many new kernel processes (-1: no limit)
    std::vector<Part> targets;  // only the jobs of these end types
    std::string workDir;        // run directory (empty: temporary, removed after success)
    bool resume = false;        // continue an existing run directory
    bool keep = false;          // keep the temporary run directory
    bool estimate = false;      // plan the new jobs and report their sizes, start no kernel
    RunOptions run;
};

struct JobRecord {
    uint64_t prime = 0;
    JobIds ids;
    std::string key, status;  // complete | split | failed
    bool fresh = false;       // computed in this invocation (else reused from its receipt)
    double seconds = 0;       // kernel wall time (from the receipt when reused)
    size_t types = 0;
    PlanInventory inventory;
    std::map<std::string, double> counters;  // numeric fields of the kernel output
    std::vector<Json> orbits;                // per-orbit records of the J kernel, without pivots
    std::string reason;
};

struct PacketField {
    uint64_t prime = 0;
    std::map<Part, uint64_t> traces;
    std::map<Part, Json> orbits;  // with pivots
    bool complete = false;        // every end type of the whole plan
    uint64_t residue = 0;
};

struct PacketRun {
    int n = 0;
    Kernel kind = Kernel::Odd;
    TowerPlan whole;
    Catalogue catalogue;
    PlanInventory wholeInventory;
    double planSeconds = 0, kernelSeconds = 0;
    bool wholeCached = false;  // the whole plan came from whole-plan.txt of the run directory
    std::vector<uint64_t> primes;
    std::vector<JobIds> groups;  // jobs of one field (or of the targets)
    std::vector<JobRecord> jobs;
    std::vector<PacketField> fields;
    std::string status;  // complete | complete_single_modulus | target_complete | bounded_pause
    long newJobs = 0, completedJobs = 0;
    bool integer = false;
    Reconstruction crt;
    std::string workDir;
};

// the whole plan of a packet run: full folded tower (odd n) or its Jackson restriction (even n)
TowerPlan packetWholePlan(int n, Kernel kind);
PacketRun runPackets(const PacketOptions &o);
}  // namespace atblocks
