// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Hash-bound receipts of the atblocks kernel jobs: what makes a run directory resumable.
//
// A run directory holds configuration.json: the binding of everything that determines the results (order,
// kernel, primes, resource arguments, batch size, kernel executable SHA-256, production options, the whole
// plan's SHA-256). It is written once; a later start with a different binding is refused. The canonical
// SHA-256 of the binding (keys sorted) is the configuration hash.
//
// Every job (prime, ids) has a folder pPRIME/KEY (KEY = jobKey(ids)) with
//   plan.txt      the kernel input of the job,
//   launch.json   the job binding, command and kernel/BLAS environment, written before the kernel starts,
//   output.json   the kernel's result, native.log its stdout/stderr,
//   receipt.json  written after the kernel ended: the job binding {configuration, prime, ids, plan_sha256},
//                 exit code, external stop, seconds, output SHA-256, the kernel's reason and the status
//                 complete | split (with the two halves as children) | failed.
// Resume: a complete receipt is reused after its binding and output hash are checked; a split receipt
// visits its children; a failed one stops the run. A folder with launch.json or output.json but no receipt
// is an interrupted attempt; it is never silently reused or overwritten (inspect and remove it).
// Splitting: a kernel stopped for a resource reason (RSS, memory, workspace, budget, reservation, payload,
// admission, bad_alloc, time, deadline, or the external watchdog) with more than one id is split into halves.
#include "atblocks/kernel.h"
#include "atblocks/packet_plan.h"

namespace atblocks {
// canonical SHA-256 of a JSON value (keys sorted, compact)
std::string canonicalHash(const Json &v);

// creates configuration.json in dir or checks that the existing one equals `binding`; returns the hash
std::string bindConfiguration(const std::string &dir, const Json &binding);

struct JobFolder {
    std::string dir, plan, launch, output, receipt, log;
};
JobFolder jobFolder(const std::string &work, uint64_t prime, const JobIds &ids);

Json jobBinding(const std::string &configuration, uint64_t prime, const JobIds &ids,
                const std::string &planSha);

enum class JobState { New, Complete, Split, Failed, Interrupted };
struct ReceiptState {
    JobState state = JobState::New;
    Json receipt;
    std::vector<JobIds> children;  // Split
};
// state of a job folder: checks the binding of an existing receipt and, for a complete one, the output hash
ReceiptState readReceipt(const JobFolder &f, const Json &binding);

// launch.json: binding, command line, the AT_* and BLAS switches of the environment, start time
void writeLaunch(const JobFolder &f, const Json &binding, const ChildProcess &process);

// whether a kernel stop is a resource stop (reason keywords or the external watchdog)
bool resourceStop(const std::string &reason, bool timedOut);

// receipt.json of a finished attempt; status complete | split | failed
Json makeReceipt(const Json &binding, const KernelAttempt &a, const std::string &outputSha,
                 const std::string &status, const std::vector<JobIds> &children);

// exclusive lock of a run directory (run.lock, flock); released when the object is destroyed
class RunLock {
  public:
    explicit RunLock(const std::string &dir);
    ~RunLock();
    RunLock(const RunLock &) = delete;
    RunLock &operator=(const RunLock &) = delete;

  private:
    int fd_ = -1;
};
}  // namespace atblocks
