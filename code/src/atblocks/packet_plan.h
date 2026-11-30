// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Packet plans of the atblocks runs for n = 15 and 16: how the end types of the whole tower are cut into
// kernel jobs, and the dependency-closed plan of each job.
//
//   n = 16 (even Jackson kernel): one job is a set of Hodge orbits {nu, nu^c} (nu^c the
//     complement in the 8 x 16 box). Its plan is the Jackson restriction of the whole restricted plan to the
//     orbits' end types: the zero-weight Hodge partner travels with its orbit as
//     helper, and every basis, local row, whole operator and composed block the two folds need is kept. The
//     kernel accepts n = 16 only as such a component ("target_component_probe"). Job ids are the packed
//     representatives min(nu, nu^c) (5 bits per part).
//   n = 15 (odd rectangular kernel): one job is a batch of end indices of the full folded tower; its
//     plan is the dependency closure of the batch (oddSubset). Job ids are the end indices.
//
// The schedule: n = 16 sorts the orbit representatives by (rank of the left basis,
// nu) and closes a packet when it holds --batch-size orbits or its cost sum q^2 would exceed 64 000 000;
// n = 15 uses the production batches of the AT(15) run (17 consecutive ranges, inputs/production-options.json
// odd_batches) for --batch-size >= 256, otherwise consecutive batches of that size.
//
// A job folder is named by the first 24 hex digits of SHA-256 of the ids as compact JSON ("[1,2,3]"), so the
// layout of a run directory equals that of the archived runs.
#include "atblocks/tower_plan.h"

namespace atblocks {
typedef std::vector<int64_t> JobIds;

// "[a,b,c]" (json.dumps(ids, separators=(',', ':')))
std::string idsText(const JobIds &ids);
// first 24 hex digits of SHA-256 of idsText
std::string jobKey(const JobIds &ids);

// Hodge orbit representative of an end type of order n: min(nu, nu^c) on parts padded to n/2
Part orbitRepresentative(const Part &nu, int n);

// Subset: the restricted J plan of the given orbits (representatives or members), with the checks of
// the archived runs (same endpoints, weights and contribution flags, same left/right/dual nodes as in `whole`)
TowerPlan componentPlan(const TowerPlan &whole, const std::vector<Part> &orbits);

// the jobs of a whole field
std::vector<JobIds> packetSchedule(const TowerPlan &whole, int batchSize);
// production batches of AT(15): consecutive ranges of end indices (odd_batches of inputs/production-options.json)
const std::vector<int> &productionOddBoundaries();
// the job that computes exactly the given end type (n = 16: its orbit; n = 15: the single end index)
JobIds targetJob(const TowerPlan &whole, const Part &nu);
// the plan of a job and the Jackson component flag of its kernel input
TowerPlan jobPlan(const TowerPlan &whole, const JobIds &ids);
std::string exportJobPlan(const TowerPlan &plan);
// the inverse of exportTower for the Jackson plan (nodes, rows, operators, end types; ambient dimensions from
// the children; zero weight = helper). The folds are not part of the text: enough for componentPlan, not for
// oddSubset. Used to cache the whole AT(16) plan in a run directory (about 30 s to recompute).
TowerPlan parseJacksonTower(const std::string &text);

// Sizes of a plan (inventory): named uncompressed arrays, not the kernel's RSS
struct PlanInventory {
    size_t contributing = 0, endpoints = 0, helpers = 0, orbits = 0, nodes = 0, fullNodes = 0, rows = 0,
           wholes = 0, composed = 0;
    int64_t maxRank = 0;          // largest left rank of an orbit (even) or end type (odd)
    int64_t maxAmbient = 0;       // ambient dimension of that node
    int64_t basisEntries = 0;     // sum over full bases of q * D
    int64_t localEntries = 0;     // sum over rows of q(source) * sum q(targets)
    int64_t wholeEntries = 0;     // sum over whole operators of q^2
    int64_t composedEntries = 0;  // sum over composed blocks of q(source row) * q(target)
    int64_t payloadBytes() const {
        return 4 * (basisEntries + localEntries + wholeEntries + composedEntries);
    }
    long double rankCubes = 0;  // sum over orbits of q^3 (dense elimination work)
};
PlanInventory planInventory(const TowerPlan &p);
}  // namespace atblocks
