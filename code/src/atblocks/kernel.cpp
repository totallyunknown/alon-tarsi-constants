// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Running the native atblocks kernels (see kernel.h).
#include "atblocks/kernel.h"
#include "core/combinatorics.h"
#include "core/process.h"
#include <unistd.h>

namespace atblocks {
const char *kernelName(Kernel k) {
    return k == Kernel::Reference ? "reference" : k == Kernel::Odd ? "odd" : "even";
}
int shapeBits(Kernel k) {
    return k == Kernel::Reference ? 4 : 5;
}

namespace {
// Production options of the optimized kernels, as in the original computation (odd_args, odd_environment,
// even_args, even): positional switches after the resource arguments, and AT_* switches. Argument 6 of the
// odd kernel is 1 only for n = 15.
std::vector<std::string> oddArgs(int n) {
    std::vector<std::string> a{"1", "32", "128", "1", "0", "0", "1", "3", "0",
                               "1", "0",  "32",  "0", "1", "0", "1", "0"};
    a[6] = n == 15 ? "1" : "0";
    return a;
}
std::vector<std::string> oddEnv(int threads) {
    return {"AT_JACKSON_INPUT_MINOR=1",      "AT_JACKSON_PIVOT_WHOLE=1",
            "AT_JACKSON_STREAM_TOP_ROWS=1",  "AT_JACKSON_TRIANGULAR_BLOCK=128",
            "AT_JACKSON_TRIANGULAR_CACHE=1", "AT_ODD_END_WORKERS=" + std::to_string(threads),
            "AT_ODD_FORM_WORKERS=1"};
}
std::vector<std::string> evenArgs() {
    return {"0", "0", "0", "1", "3", "0", "1", "0", "1", "0", "128", "0", "1", "0", "1", "0", "0", "0", "0"};
}
std::vector<std::string> evenEnv() {
    return {"VECLIB_MAXIMUM_THREADS=1",
            "AT_JACKSON_CONGRUENCE=1",
            "AT_JACKSON_CLOSE_PANEL=256",
            "AT_JACKSON_ACCUM_MODE=2",
            "AT_JACKSON_ORIENTED_CACHE=0",
            "AT_JACKSON_STREAM_TOP_ROWS=1",
            "AT_JACKSON_STREAM_HODGE=1",
            "AT_JACKSON_PACKED_READS=1",
            "AT_JACKSON_DENSE_GATE_MIX=1",
            "AT_JACKSON_PIVOT_WHOLE=1",
            "AT_JACKSON_GRAM_END_GATE=1",
            "AT_JACKSON_SPARSE_GRAM=0",
            "AT_JACKSON_LIVE_BATCH=1",
            "AT_JACKSON_LIVE_BYTES=4000000000",
            "AT_JACKSON_COARSE_BYTES=1000000000",
            "AT_JACKSON_LIVE_TYPES=8",
            "AT_JACKSON_GLOBAL_Z=1",
            "AT_JACKSON_GLOBAL_BYTES=9000000000",
            "AT_JACKSON_GLOBAL_TABLE_BYTES=512000000",
            "AT_JACKSON_GLOBAL_WINDOW_TYPES=32",
            "AT_JACKSON_RECEIVER_WORK=1",
            "AT_JACKSON_PHASE_WORK=1",
            "AT_JACKSON_END_PANEL=256",
            "AT_JACKSON_SYMUPDATE=1",
            "AT_JACKSON_SYMUPDATE_TILE=512",
            "AT_JACKSON_CONSUME_END=1",
            "AT_JACKSON_INPUT_MINOR=1",
            "AT_JACKSON_VERIFY_INPUT_MINOR=0",
            "AT_JACKSON_TRIANGULAR_CACHE=1",
            "AT_JACKSON_TRIANGULAR_BLOCK=128",
            "AT_JACKSON_VERIFY_TRIANGULAR=0",
            "AT_JACKSON_BASIS_PANEL=1",
            "AT_JACKSON_VERIFY_BASIS_PANEL=0",
            "AT_JACKSON_WIDE_CLOSE=1",
            "AT_JACKSON_PAIR_CLOSE=1",
            "AT_JACKSON_CLOSE_INVERSES=2",
            "AT_JACKSON_VERIFY_CLOSE_INVERSES=0",
            "AT_JACKSON_STREAM_WINO=2",
            "AT_JACKSON_STREAM_WINO_MIN=8192",
            "AT_JACKSON_STREAM_WINO_PANEL=1024",
            "AT_JACKSON_DIRECT_PRODUCTS=1",
            "AT_JACKSON_SELECT_INVERSE_BLOCK=256"};
}

// one line of the kernel's progress file (written by the kernel every second)
void liveProgress(const std::string &path, const char *kernel, uint64_t prime, double elapsed) {
    try {
        Json p = readJson(path);
        auto get = [&](const char *k) {
            return p.has(k) ? std::to_string(p[k].integer()) : std::string("?");
        };
        fprintf(stderr, "  [atblocks %s p = %llu, %.0f s] phase %s, bases %s/%s, rows %s/%s, types %s/%s\n",
                kernel, (unsigned long long)prime, elapsed, get("phase").c_str(), get("bases_done").c_str(),
                get("bases_planned").c_str(), get("rows_done").c_str(), get("rows_planned").c_str(),
                get("types_done").c_str(), get("types_planned").c_str());
    } catch (...) {
    }
}
}  // namespace

std::string kernelPath(const RunOptions &o, Kernel k) {
#ifdef ATBLOCKS_KERNEL_DIR
    std::string dir = o.kernelDir.empty() ? ATBLOCKS_KERNEL_DIR : o.kernelDir;
#else
    std::string dir = o.kernelDir.empty() ? "." : o.kernelDir;
#endif
    std::string path = dir + "/atblocks-" + kernelName(k) + (o.noBlas ? "-noblas" : "");
    if (access(path.c_str(), X_OK) != 0)
        throw std::runtime_error("atblocks kernel not found: " + path + " (build with cmake --build build)");
    return path;
}

ChildProcess kernelProcess(Kernel k, int n, const std::string &plan, const std::string &output,
                           uint64_t prime, const RunOptions &o) {
    if (o.threads < 1 || o.threads > 90)
        throw std::runtime_error("atblocks: 1..90 kernel threads");
    if (o.ramGb <= 0)
        throw std::runtime_error("atblocks: the RSS threshold must be positive");
    if (o.seconds <= 0)
        throw std::runtime_error("atblocks: the time limit must be positive");
    unsigned long long rss = (unsigned long long)(o.ramGb * 1e9);
    unsigned long long workspace = std::min<unsigned long long>(6000000000ull, rss / 3);
    ChildProcess child;
    child.argv = {kernelPath(o, k), plan, output, std::to_string(o.seconds)};
    if (k == Kernel::Reference) {
        // plan output seconds entries prime threads row_array_bytes rss_threshold allow_target
        for (std::string a :
             {std::string("10000000000"), std::to_string(prime), std::to_string(o.threads),
              std::to_string(workspace), std::to_string(rss), std::string("1")})
            child.argv.push_back(a);
    } else {
        // plan output seconds prime threads rss workspace options...
        for (std::string a : {std::to_string(prime), std::to_string(o.threads), std::to_string(rss),
                              std::to_string(workspace)})
            child.argv.push_back(a);
        std::vector<std::string> options = k == Kernel::Odd ? oddArgs(n) : evenArgs();
        child.argv.insert(child.argv.end(), options.begin(), options.end());
    }
    // environment: inherited kernel and BLAS switches dropped, one BLAS thread per worker, production
    // switches
    child.dropEnvPrefixes = {"AT_", "VECLIB_", "OPENBLAS_", "OMP_", "MKL_"};
    child.env = {"VECLIB_MAXIMUM_THREADS=1", "OPENBLAS_NUM_THREADS=1", "OMP_NUM_THREADS=1",
                 "MKL_NUM_THREADS=1"};
    if (k != Kernel::Reference) {
        std::vector<std::string> extra = k == Kernel::Odd ? oddEnv(o.threads) : evenEnv();
        child.env.insert(child.env.end(), extra.begin(), extra.end());
    }
    if (k == Kernel::Even && o.cacheGb > 0) {  // optional basis cache, private to run and field
        if (o.cacheDir.empty())
            throw std::runtime_error("atblocks: basis cache without a directory");
        child.env.push_back("AT_BASIS_CACHE_MODE=1");
        child.env.push_back("AT_BASIS_CACHE_DIRECTORY=" + o.cacheDir);
        child.env.push_back("AT_BASIS_CACHE_BYTES=" + std::to_string((unsigned long long)(o.cacheGb * 1e9)));
    }
    child.log = output + ".log";
    child.timeoutSeconds = o.seconds + 15;  // the kernel's own limit plus a grace period
    // hard memory guard: the kernel's own monitor (threshold ramGb) is cooperative and may overshoot briefly
    child.rssLimitBytes = std::max(1.25 * o.ramGb, o.ramGb + 1.0) * 1e9;
    return child;
}

KernelAttempt attemptKernel(const ChildProcess &process, Kernel k, uint64_t prime) {
    ChildProcess child = process;
    std::string output = child.argv.at(2);
    double lastLive = 0;
    child.onWait = [&](double elapsed) {
        if (elapsed - lastLive >= 60) {  // progress of long kernel runs on stderr, once a minute
            liveProgress(output + ".progress.json", kernelName(k), prime, elapsed);
            lastLive = elapsed;
        }
    };
    KernelAttempt a;
    a.child = runChild(child);
    if (access(output.c_str(), R_OK) == 0) {
        try {
            a.output = readJson(output);
            a.hasOutput = true;
        } catch (std::exception &) {
        }
    }
    return a;
}

KernelRun runKernel(Kernel k, int n, const std::string &plan, const std::string &output, uint64_t prime,
                    const RunOptions &o) {
    ChildProcess child = kernelProcess(k, n, plan, output, prime, o);
    unsigned long long rss = (unsigned long long)(o.ramGb * 1e9);
    KernelAttempt a = attemptKernel(child, k, prime);
    ChildResult c = a.child;
    KernelRun run;
    run.log = child.log;
    run.seconds = c.seconds;
    run.exitCode = c.exitCode;
    if (c.timedOut || c.memoryStopped)
        throw std::runtime_error(std::string("atblocks: kernel ") + kernelName(k) + " exceeded the " +
                                 (c.timedOut ? "time limit" : "external memory guard"));
    if (!a.hasOutput)
        throw std::runtime_error(std::string("atblocks: kernel ") + kernelName(k) + " gave no result (exit " +
                                 std::to_string(run.exitCode) + ", log " + run.log + ")");
    run.output = a.output;
    if (run.exitCode != 0 || run.output["status"].str() != "complete") {
        std::string reason = run.output.has("reason") ? run.output["reason"].str() : "";
        throw std::runtime_error(std::string("atblocks: kernel ") + kernelName(k) + " stopped: " + reason +
                                 " (log " + run.log + ")");
    }
    if (run.output.has("peak_rss_bytes") && (unsigned long long)run.output["peak_rss_bytes"].integer() > rss)
        throw std::runtime_error("atblocks: kernel exceeded the RSS threshold");
    return run;
}
}  // namespace atblocks
