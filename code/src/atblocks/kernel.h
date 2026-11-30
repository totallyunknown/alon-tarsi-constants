// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// The native atblocks kernels (src/atblocks/kernels, built as atblocks-reference/-odd/-even and *-noblas) and
// how they are run: one child process per field and plan component, with the resource arguments and the
// production options of inputs/production-options.json, BLAS limited to one thread per worker, a wall-clock
// watchdog, the kernel's own RSS monitor and an external memory guard.
//
// The kernels are separate processes because their state lives in file-level static variables that are
// assumed fresh at process start, and because a child process isolates kernel failures from the driver.
#include "core/json.h"
#include "core/process.h"
#include "atblocks/exactness.h"

namespace atblocks {
enum class Kernel { Reference, Odd, Even };
const char *kernelName(Kernel k);
// packed shape codes: 4 bits per part for the reference plans, 5 for the tower plans
int shapeBits(Kernel k);

struct RunOptions {
    int threads = 1;        // kernel worker threads
    double ramGb = 8;       // kernel RSS threshold in decimal GB
    int seconds = 3600;     // per kernel process
    std::string kernelDir;  // where the kernel executables are (default: the build directory)
    std::string workDir;    // plans, outputs and logs
    bool noBlas = false;    // the kernel built without BLAS (scalar modular products)
    double cacheGb = 0;     // even kernel: bounded basis cache of this size (0: off)
    std::string cacheDir;   // its directory (private to the run and the prime field)
};

struct KernelRun {
    Json output;  // the kernel's result JSON
    double seconds = 0;
    int exitCode = 0;
    std::string log;  // path of the kernel's stdout/stderr
};

std::string kernelPath(const RunOptions &o, Kernel k);

// The kernel process (command line, environment, log, watchdog), checked against the resource options; not
// started.
ChildProcess kernelProcess(Kernel k, int n, const std::string &plan, const std::string &output,
                           uint64_t prime, const RunOptions &o);
// One attempt: runs the process and reads its output if there is one; does not throw when the kernel
// stops (resource stop, failure), so that the caller can split the job or record the failure.
struct KernelAttempt {
    ChildResult child;
    bool hasOutput = false;
    Json output;
};
KernelAttempt attemptKernel(const ChildProcess &process, Kernel k, uint64_t prime);
// runs kernel k for order n on one plan and one prime (the odd and even kernels with their production
// options); throws with the kernel's reason if it does not complete
KernelRun runKernel(Kernel k, int n, const std::string &plan, const std::string &output, uint64_t prime,
                    const RunOptions &o);
}  // namespace atblocks
