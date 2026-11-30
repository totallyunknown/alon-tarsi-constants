// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// The atblocks AT calculator (see calculator.h).
#include "atblocks/calculator.h"
#include "core/modular.h"
#include "core/process.h"

namespace atblocks {
// the numeric top-level fields of a kernel output (times, sizes, peak RSS)
static void addKernelCounters(std::map<std::string, double> &stats, const Json &output) {
    for (auto &kv : output.obj) {
        const Json &v = kv.second;
        if (v.type == Json::Int || v.type == Json::Bool)
            stats[kv.first] += (double)v.i;
        else if (v.type == Json::Real)
            stats[kv.first] += v.r;
    }
}

Catalogue referenceCatalogue(const WholePlan &plan) {
    Catalogue c;
    for (auto &e : plan.ends) {
        if (e.weight != endWeightHookContent(e.nu, plan.m))
            throw std::runtime_error("atblocks: catalogue disagrees with the hook-content formula");
        if (!c.emplace(e.nu, CatalogueEntry{e.weight, -1, -1}).second)
            throw std::runtime_error("atblocks: duplicate end type");
    }
    return c;
}

static FieldResult absorb(const Json &x, int n, const Catalogue &cat, Kernel kind, double seconds) {
    FieldResult f;
    f.prime = (uint64_t)x["prime"].integer();
    f.traces = validateTraces(x, n, cat, kind);
    f.residue = fieldResidue(x, n, cat, kind);
    f.seconds = seconds;
    addKernelCounters(f.stats, x);
    return f;
}

// One field of the optimized odd or even kernel as a single-field control for n <= 14 (fields
// 58957 < p < 65536); orders 15 and 16 run in packets (jobs.h).
static void calculateOptimized(int n, const CalcOptions &o, CalcResult &R) {
    if (!o.prime)
        throw std::runtime_error(
            "atblocks: the optimized kernels are single-field controls here (give --prime)");
    if (!isPrime(o.prime) || o.prime <= 58957 || o.prime >= 65536)
        throw std::runtime_error("atblocks: optimized prime range is 58957 < p < 65536");
    if (n > 14)
        throw std::runtime_error(
            "atblocks: orders 15 and 16 run in packets (atblocks run N)");
    if ((o.kind == Kernel::Odd) != (n % 2 == 1))
        throw std::runtime_error("atblocks: the odd kernel needs odd n, the even kernel even n");
    double t0 = nowSeconds();
    R.tower = fullTower(n);
    if (o.kind == Kernel::Even)
        R.tower = restrictedPlan(R.tower);
    R.catalogue = towerCatalogue(R.tower);
    std::vector<std::vector<int>> groups;
    if (o.kind == Kernel::Odd)
        for (size_t i = 0; i < R.tower.end.size(); i += 256) {
            std::vector<int> g;
            for (size_t k = i; k < std::min(R.tower.end.size(), i + 256); k++)
                g.push_back((int)k);
            groups.push_back(g);
        }
    else
        groups.push_back({});
    R.groups = groups.size();
    R.planSeconds = nowSeconds() - t0;
    R.workDir = makeWorkDir(o.run.workDir, "atblocks-n" + std::to_string(n));
    FieldResult f;
    f.prime = o.prime;
    for (size_t g = 0; g < groups.size(); g++) {
        TowerPlan part = o.kind == Kernel::Odd ? oddSubset(R.tower, groups[g]) : R.tower;
        Catalogue expected = towerCatalogue(part);
        std::string planPath = R.workDir + "/plan-" + std::to_string(g) + ".txt";
        std::ofstream(planPath) << exportTower(part, o.kind == Kernel::Even ? 0 : -1);
        std::string out = R.workDir + "/p" + std::to_string(o.prime) + "-" + std::to_string(g) + ".json";
        KernelRun k = runKernel(o.kind, n, planPath, out, o.prime, o.run);
        auto traces = validateTraces(k.output, n, expected, o.kind);
        const Json *at = k.output.find("AT_residue");
        if (at && !at->isNull())
            fieldResidue(k.output, n, expected, o.kind);
        for (auto &kv : traces)
            if (!f.traces.emplace(kv.first, kv.second).second && f.traces[kv.first] != kv.second)
                throw std::runtime_error("atblocks: conflicting duplicate trace");
        addKernelCounters(f.stats, k.output);
        f.seconds += k.seconds;
        R.kernelSeconds += k.seconds;
    }
    if (f.traces.size() != R.catalogue.size())
        throw std::runtime_error("atblocks: incomplete whole-field coverage");
    auto nd = normalized(f.traces, n, R.catalogue, o.kind);
    mpz_class P((unsigned long)o.prime);
    f.residue = modNonneg(nd.first * invMod(nd.second, P), P).get_ui();
    R.fields.push_back(f);
    if (!o.keep && o.run.workDir.empty())
        removeTree(R.workDir);
}

CalcResult calculate(int n, const CalcOptions &o) {
    CalcResult R;
    R.n = n;
    R.kind = o.kind;
    if (n < 3 || n > 16)
        throw std::runtime_error("atblocks: supported orders 3..16");
    if (o.kind != Kernel::Reference) {
        calculateOptimized(n, o, R);
        return R;
    }
    if (n > 14)
        throw std::runtime_error("atblocks: the reference kernel supports 3..14");
    double t0 = nowSeconds();
    R.plan = makeWholePlan(n, false);
    R.catalogue = referenceCatalogue(R.plan);
    R.planSeconds = nowSeconds() - t0;
    std::vector<uint64_t> primes;
    FieldSchedule s = fieldSchedule(n);
    if (o.prime) {
        if (!isPrime(o.prime) || o.prime <= 127 || o.prime > 2147483647ull)
            throw std::runtime_error("atblocks: invalid prime for the reference kernel");
        primes = {o.prime};
    } else {
        primes = s.primary;
        primes.push_back(s.control);
    }
    R.workDir = makeWorkDir(o.run.workDir, "atblocks-n" + std::to_string(n));
    std::string planPath = R.workDir + "/whole.plan";
    {
        std::ofstream f(planPath);
        f << exportPlan(R.plan);
        if (!f)
            throw std::runtime_error("cannot write " + planPath);
    }
    for (uint64_t p : primes) {
        std::string out = R.workDir + "/p" + std::to_string(p) + ".json";
        KernelRun run = runKernel(Kernel::Reference, n, planPath, out, p, o.run);
        R.fields.push_back(absorb(run.output, n, R.catalogue, Kernel::Reference, run.seconds));
        R.kernelSeconds += run.seconds;
    }
    if (!o.prime) {
        std::vector<std::pair<uint64_t, uint64_t>> pairs;
        for (auto &f : R.fields)
            pairs.push_back({f.prime, f.residue});
        R.crt = reconstruct(n, pairs);
        R.integer = true;
    }
    if (!o.keep && o.run.workDir.empty())
        removeTree(R.workDir);
    return R;
}
}  // namespace atblocks
