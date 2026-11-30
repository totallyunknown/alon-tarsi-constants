// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// atblocks: exact Alon-Tarsi constants AT(n), 3 <= n <= 16, by block traces modulo primes and the Chinese
// remainder theorem. Command line of the stand-alone package; the calculation itself is in src/atblocks.
//
//   atblocks run N [--kernel reference|odd|even] [--prime P] [--threads T] [--ram-gb G] [--seconds S]
//                  [--no-blas] [--work DIR] [--keep] [--kernels DIR]
//       N <= 14: the reference kernel over all prime fields of the schedule and the exact CRT, or with
//       --prime one field of the chosen kernel (no integer claim).
//       N = 15, 16 (or any packet option): the optimized kernels in packets with hash-bound receipts,
//       options --prime P, --batch-size B, --max-new-jobs K, --resume, --target NU[/NU...], --cache-gb G;
//       with --archive DIR the computed block traces are compared with the archived ones.
//   atblocks plan N [--kernel reference|odd|even] [--both] [--out FILE]
//       the plan of a kernel with its sizes; --out writes the kernel input.
//   atblocks verify [--data DIR] [--orders 11,...,16]
//       the residue data of the repository (default ../residues): partitions against the planner, weights,
//       complementary pairs, normalization of every field and the CRT of the paper, without kernels.
//   atblocks verify --archive DIR [--orders 13,14,15,16] [--no-plans]
//       the full archive of the original computation: package hashes and the same checks on its field files.
//   atblocks traces N (--data DIR | --archive DIR | --dir RUNDIR) [--out FILE]
//       even N: every single block trace T_nu as an exact integer from all fields (Lemmas 3.10, 3.11), the
//       weighted sum against Theorem 3.8, signs, zeros and the gcd; RUNDIR is a run directory of
//       `run N --work DIR --keep` (the reference kernel's field files pP.json).
//   atblocks export N (--archive DIR | --dir RUNDIR) [--to DIR]
//       writes the residue data traces/nN.tsv.gz of order N (default ../residues) and checks it.
#include "atblocks/archive_traces.h"
#include "atblocks/calculator.h"
#include "atblocks/jobs.h"
#include "atblocks/residue_data.h"
#include "atblocks/traces.h"
#include "atblocks/verify.h"
#include "core/modular.h"
#include <cmath>
#include <cstring>
#include <dirent.h>

using namespace atblocks;

namespace {

// AT(n) for 3 <= n <= 16 (Table 1 of the paper; for n <= 10 OEIS A065711)
const char *kKnown[] = {
    nullptr, nullptr, "1", "-1", "4", "-24", "2304", "368640", "6210846720", "2086844497920",
    "27369126116720640000", "9904985329671708711321600", "10643344143791234193695528976384000",
    "-73133376277649894424387922335746752512000", "24040533935192477180932610082418587721375363891200000",
    "-3995849544144290115745505286477796810240248915853049856000000",
    "10226392768122068896613190789663904510054769039698648521737239787470848000000"};

struct Options {
    std::map<std::string, std::string> values;
    std::set<std::string> flags;
    std::vector<std::string> positional;
    std::string str(const std::string &k, const std::string &d = "") const {
        auto it = values.find(k);
        return it == values.end() ? d : it->second;
    }
    long num(const std::string &k, long d) const { return values.count(k) ? std::stol(values.at(k)) : d; }
    double real(const std::string &k, double d) const {
        return values.count(k) ? std::stod(values.at(k)) : d;
    }
    bool flag(const std::string &k) const { return flags.count(k) > 0; }
    bool given(const std::string &k) const { return values.count(k) > 0 || flags.count(k) > 0; }
};

const std::set<std::string> kFlags = {"no-blas", "keep", "resume", "estimate", "both", "no-plans"};

Options parse(int argc, char **argv, int from) {
    Options o;
    for (int i = from; i < argc; i++) {
        std::string a = argv[i];
        if (a.rfind("--", 0) == 0) {
            std::string k = a.substr(2);
            if (kFlags.count(k))
                o.flags.insert(k);
            else if (i + 1 < argc)
                o.values[k] = argv[++i];
            else
                throw std::runtime_error("option --" + k + " needs a value");
        } else
            o.positional.push_back(a);
    }
    return o;
}

Kernel kernelOption(const Options &o, Kernel d) {
    std::string k = o.str("kernel");
    if (k.empty())
        return d;
    if (k == "odd")
        return Kernel::Odd;
    if (k == "even")
        return Kernel::Even;
    if (k != "reference")
        throw std::runtime_error("--kernel: reference, odd or even");
    return Kernel::Reference;
}

RunOptions runOptions(const Options &o) {
    RunOptions r;
    r.threads = (int)o.num("threads", 4);
    r.ramGb = o.real("ram-gb", 8);
    r.seconds = (int)o.num("seconds", 3600);
    r.kernelDir = o.str("kernels");
    r.noBlas = o.flag("no-blas");
    r.cacheGb = o.real("cache-gb", 0);
    return r;
}

std::vector<Part> partitions(const std::string &text) {
    std::vector<Part> out;
    std::stringstream s(text);
    std::string one;
    while (std::getline(s, one, '/')) {
        Part nu;
        std::string digits;
        for (char c : one + ",")
            if (isdigit((unsigned char)c))
                digits += c;
            else if (!digits.empty()) {
                nu.push_back(std::stoi(digits));
                digits.clear();
            }
        if (!nu.empty())
            out.push_back(nu);
    }
    return out;
}

// compares a residue with the known value of AT(n), if there is one
int compareResidue(int n, uint64_t prime, uint64_t residue) {
    if (n < 2 || n > 16)
        return 0;
    mpz_class z(kKnown[n]), p((unsigned long)prime);
    bool g = modNonneg(z, p) == mpz_class((unsigned long)residue);
    printf("  Known AT(%d) modulo %llu: %s\n", n, (unsigned long long)prime, g ? "agrees" : "DIFFERS");
    return g ? 0 : 2;
}

int comparePublished(int n, const mpz_class &at) {
    if (n < 2 || n > 16)
        return 0;
    bool g = at == mpz_class(kKnown[n]);
    printf("  Known AT(%d): %s\n", n, g ? "agrees" : "DIFFERS");
    return g ? 0 : 2;
}

int cmdPackets(int n, const Options &a) {
    PacketOptions o;
    o.n = n;
    o.kind = n % 2 ? Kernel::Odd : Kernel::Even;
    o.prime = (uint64_t)std::stoull(a.str("prime", "0"));
    o.batchSize = (int)a.num("batch-size", 256);
    o.maxNewJobs = a.num("max-new-jobs", -1);
    o.targets = partitions(a.str("target"));
    o.workDir = a.str("work");
    o.resume = a.flag("resume");
    o.keep = a.flag("keep");
    o.estimate = a.flag("estimate");
    o.run = runOptions(a);
    PacketRun R = runPackets(o);
    const PlanInventory &W = R.wholeInventory;
    printf("AT(%d), %s kernel in packets%s, run time %.2f s\n", n,
           o.kind == Kernel::Even ? "even (second formula)" : "odd", o.run.noBlas ? " without BLAS" : "",
           R.planSeconds + R.kernelSeconds);
    printf("  Plan: %zu end types (%zu zero-weight helpers), %zu basis nodes, largest rank %lld\n",
           W.endpoints, W.helpers, W.nodes, (long long)W.maxRank);
    printf("  Status: %s; %ld new job(s), %ld complete job(s)\n", R.status.c_str(), R.newJobs, R.completedJobs);
    if (!o.workDir.empty() || R.status == "bounded_pause")
        printf("  Run directory: %s\n", R.workDir.c_str());
    int rc = 0;
    for (auto &f : R.fields)
        if (f.complete && !f.traces.empty()) {
            printf("  Field %llu: AT residue %llu (%zu block traces)\n", (unsigned long long)f.prime,
                   (unsigned long long)f.residue, f.traces.size());
            rc = std::max(rc, compareResidue(n, f.prime, f.residue));
        }
    std::string archive = a.str("archive", "archive");
    for (auto &f : R.fields)
        if (!f.traces.empty() && n >= 13 && archivedFieldExists(archive, n, f.prime)) {
            ArchivedField ar = readArchivedField(archive, n, f.prime, true);
            ArchiveComparison c = compareWithArchive(ar, f.traces, f.orbits);
            printf("  Archive field %llu: %zu/%zu block traces equal", (unsigned long long)f.prime, c.tracesEqual,
                   c.traces);
            if (c.orbits)
                printf(", %zu/%zu orbit records equal (trace, rank, ambient, candidates, passes, pivots)",
                       c.orbitsEqual, c.orbits);
            printf("\n");
            for (size_t k = 0; k < c.differences.size() && k < 10; k++)
                printf("    %s\n", c.differences[k].c_str());
            rc = c.equal() ? rc : 2;
        }
    if (R.integer) {
        for (auto &c : R.crt.checks)
            printf("  CRT: %s\n", c.c_str());
        printf("  AT(%d) = %s\n", n, R.crt.at.get_str().c_str());
        rc = std::max(rc, comparePublished(n, R.crt.at));
    } else
        printf("  No integer claim (%s)\n", R.status.c_str());
    return rc;
}

int cmdRun(const Options &a) {
    if (a.positional.empty())
        throw std::runtime_error("run: order N missing");
    int n = std::stoi(a.positional[0]);
    bool packets = n >= 15;
    for (const char *k : {"target", "resume", "max-new-jobs", "batch-size", "cache-gb", "estimate"})
        packets = packets || a.given(k);
    if (packets)
        return cmdPackets(n, a);
    CalcOptions o;
    o.run = runOptions(a);
    o.run.workDir = a.str("work");
    o.keep = a.flag("keep");
    o.kind = kernelOption(a, Kernel::Reference);
    o.prime = (uint64_t)std::stoull(a.str("prime", "0"));
    CalcResult R = calculate(n, o);
    printf("AT(%d), %s kernel%s, run time %.2f s\n", n, kernelName(R.kind), o.run.noBlas ? " without BLAS" : "",
           R.planSeconds + R.kernelSeconds);
    if (R.kind == Kernel::Reference)
        printf("  Plan: %zu end types, %zu basis nodes, largest rank %lld, %zu local rows\n", R.plan.ends.size(),
               R.plan.nodes.size(), (long long)R.plan.largestRank(), R.plan.rows.size());
    for (auto &f : R.fields)
        printf("  Field %llu: AT residue %llu, %.2f s, peak RSS %.0f MB\n", (unsigned long long)f.prime,
               (unsigned long long)f.residue, f.seconds, (f.stats.count("peak_rss_bytes") ? f.stats.at("peak_rss_bytes") : 0.0) / 1e6);
    if (!R.integer) {
        printf("  Single field only: no integer claim\n");
        if (R.fields.size() != 1)
            return 0;
        int rc = compareResidue(n, R.fields[0].prime, R.fields[0].residue);
        std::string archive = a.str("archive", "archive");
        if (R.kind == Kernel::Even && archiveExists(archive)) {
            bool equal = false;
            long compared = compareArchivedEvenTraces(archive, n, R.fields[0].prime, R.fields[0].traces, equal);
            if (compared >= 0) {
                printf("  Archived block traces (inputs/even-%d/reference.json): %ld compared, %s\n", n, compared,
                       equal ? "all equal" : "DIFFERENT");
                rc = equal ? rc : 2;
            }
        }
        return rc;
    }
    for (auto &c : R.crt.checks)
        printf("  CRT: %s\n", c.c_str());
    printf("  AT(%d) = %s\n", n, R.crt.at.get_str().c_str());
    return comparePublished(n, R.crt.at);
}

int cmdPlan(const Options &a) {
    if (a.positional.empty())
        throw std::runtime_error("plan: order N missing");
    int n = std::stoi(a.positional[0]);
    Kernel kernel = kernelOption(a, Kernel::Reference);
    std::string out = a.str("out"), text;
    if (kernel == Kernel::Reference) {
        WholePlan plan = makeWholePlan(n, a.flag("both"));
        printf("plan of order %d (reference kernel), exponent m = %d, %.2f s\n", n, plan.m, plan.seconds);
        printf("  end types %zu, basis nodes %zu, local rows %zu, largest rank %lld\n", plan.ends.size(),
               plan.nodes.size(), plan.rows.size(), (long long)plan.largestRank());
        if (!out.empty())
            text = exportPlan(plan);
    } else {
        bool even = kernel == Kernel::Even;
        if (even == (n % 2 == 1))
            throw std::runtime_error("the odd kernel needs odd n, the even kernel even n");
        TowerPlan t = fullTower(n);
        if (even)
            t = restrictedPlan(t);
        int64_t qmax = 0;
        for (int i : t.full)
            qmax = std::max(qmax, t.nodes[i].q);
        size_t helpers = 0;
        for (auto &e : t.end)
            helpers += !e.contributes;
        printf("plan of order %d (%s kernel), %.2f s\n", n, even ? "even" : "odd", t.seconds);
        printf("  end types %zu (%zu zero-weight helpers), basis nodes %zu, rows %zu, largest rank %lld\n",
               t.end.size(), helpers, t.nodes.size(), t.rows.size(), (long long)qmax);
        if (!out.empty())
            text = exportTower(t, even ? 0 : -1);
    }
    if (!out.empty()) {
        std::ofstream f(out);
        f << text;
        if (!f)
            throw std::runtime_error("cannot write " + out);
        printf("  plan written to %s\n", out.c_str());
    }
    return 0;
}

std::vector<int> ordersOption(const Options &a, const std::string &fallback) {
    std::vector<int> orders;
    std::stringstream s(a.str("orders", fallback));
    for (std::string x; std::getline(s, x, ',');)
        orders.push_back(std::stoi(x));
    return orders;
}

// the residue data of the repository (residues/): no kernels, a few seconds per order
int cmdVerifyResidues(const Options &a) {
    std::string dir = a.str("data", "../residues");
    int rc = 0;
    for (int n : ordersOption(a, "11,12,13,14,15,16")) {
        VerifyOrder V = verifyResidues(dir, n);
        printf("AT(%d) from the residue data in %s: %zu fields x %zu partitions, %.1f s\n", n, dir.c_str(), V.fields,
               V.types, V.seconds);
        for (auto &line : V.checks)
            printf("  %s\n", line.c_str());
        printf("  AT(%d) = %s\n", n, V.at.get_str().c_str());
        rc = std::max(rc, comparePublished(n, V.at));
    }
    return rc;
}

int cmdVerify(const Options &a) {
    if (!a.given("archive"))
        return cmdVerifyResidues(a);
    std::string archive = a.str("archive");
    if (!archiveExists(archive))
        throw std::runtime_error("no archive at " + archive + " (evidence/index.json missing)");
    PackageCheck c = verifyPackage(archive);
    printf("Archive %s: %zu files in MANIFEST.json, %zu present and equal (SHA-256), %zu absent\n",
           archive.c_str(), c.files, c.present, c.missing);
    int rc = 0;
    for (int n : ordersOption(a, "13,14,15,16")) {
        VerifyOrder V = verifyOrder(archive, n, !a.flag("no-plans"));
        printf("AT(%d) from the archived modular traces: %zu fields x %zu end types, %.1f s\n", n, V.fields,
               V.types, V.seconds);
        for (auto &line : V.checks)
            printf("  %s\n", line.c_str());
        printf("  AT(%d) = %s\n", n, V.at.get_str().c_str());
        rc = std::max(rc, comparePublished(n, V.at));
    }
    return rc;
}

// all fields of one order: from the residue data (residues/traces), from the archive (evidence/nN) or from a kept run
// directory of the reference kernel
std::vector<std::pair<uint64_t, std::map<Part, uint64_t>>> loadFields(const Options &a, int n) {
    std::vector<std::pair<uint64_t, std::map<Part, uint64_t>>> fields;
    if (a.given("data"))
        return readTraceResidues(a.str("data"), n);
    if (a.given("archive")) {
        for (uint64_t p : archivedPrimes(a.str("archive"), n))
            fields.push_back({p, readArchivedField(a.str("archive"), n, p, false).traces});
        return fields;
    }
    std::string dir = a.str("dir");
    if (dir.empty())
        throw std::runtime_error("give --data DIR, --archive DIR or --dir RUNDIR");
    DIR *dp = opendir(dir.c_str());
    if (!dp)
        throw std::runtime_error("traces: cannot read " + dir);
    std::vector<std::string> names;
    while (dirent *e = readdir(dp)) {
        std::string f = e->d_name;
        if (f.size() > 6 && f[0] == 'p' && f.substr(f.size() - 5) == ".json" && f.find(".progress") == std::string::npos)
            names.push_back(f);
    }
    closedir(dp);
    std::sort(names.begin(), names.end());
    for (auto &f : names) {
        Json x = readJson(dir + "/" + f);
        if (x["n"].integer() != n || x["status"].str() != "complete")
            throw std::runtime_error("traces: " + f + " is not a complete field of order " + std::to_string(n));
        uint64_t p = (uint64_t)x["prime"].integer();
        std::map<Part, uint64_t> t;
        const Json &blocks = x["blocks"];
        for (size_t i = 0; i < blocks.size(); i++)
            t[unpack((uint64_t)blocks.at(i)["nu"].integer(), shapeBits(Kernel::Reference))] =
                (uint64_t)blocks.at(i)["trace"].integer();
        fields.push_back({p, t});
    }
    return fields;
}

int cmdTraces(const Options &a) {
    if (a.positional.empty())
        throw std::runtime_error("traces: order N missing");
    int n = std::stoi(a.positional[0]);
    if (n < 4 || n > 16 || n % 2)
        throw std::runtime_error("traces: N must be even, 4 <= N <= 16");
    auto fields = loadFields(a, n);
    TraceCertificate C = certifyEvenTraces(n, fields, mpz_class(kKnown[n]));
    printf("Block traces of order %d from %zu fields (log2 of the product of the primes %.1f)\n", n, C.fields,
           C.log2Modulus);
    printf("  %zu traces reconstructed as integers; largest bound H_nu H_nu^c of Lemma 3.11: 2^%.1f\n", C.traces,
           C.log2MaxBound);
    printf("  %zu traces equal to the trace of their complementary partition (Lemma 3.9)\n", C.pairsChecked);
    printf("  both formulas of Theorem 3.8 give AT(%d) exactly\n", n);
    printf("  %zu negative, %zu zero; the negative terms amount to %.2e of the sum\n", C.negative, C.zero,
           std::fabs(C.negativeShare));
    printf("  gcd of the traces: %s", C.gcd.get_str().c_str());
    if (C.gcdTwoExponentBeyond >= 0)
        printf(" = 2^%d (%d!)^4", C.gcdTwoExponentBeyond, n / 2);
    printf("; (%d!)^4 divides every trace: %s\n", n / 2, C.factorialDividesAll ? "yes" : "no");
    if (a.given("out")) {
        FILE *f = fopen(a.str("out").c_str(), "w");
        if (!f)
            throw std::runtime_error("traces: cannot write " + a.str("out"));
        fprintf(f, "nu,weight,trace\n");
        for (auto &kv : C.values)
            fprintf(f, "\"%s\",%s,%s\n", partitionText(kv.first).c_str(),
                    glDimension(conjugate(kv.first), n).get_str().c_str(), kv.second.get_str().c_str());
        fclose(f);
        printf("  written to %s\n", a.str("out").c_str());
    }
    return 0;
}

// writes residues/traces/nN.tsv.gz from the archive or a kept run directory, in the field order of at-residues.json,
// and checks the result like verify
int cmdExport(const Options &a) {
    if (a.positional.empty())
        throw std::runtime_error("export: order N missing");
    int n = std::stoi(a.positional[0]);
    if (a.given("data"))
        throw std::runtime_error("export: --data is the target, give it as --to DIR");
    std::string dir = a.str("to", "../residues");
    auto loaded = loadFields(a, n);
    std::map<uint64_t, std::map<Part, uint64_t>> byPrime(loaded.begin(), loaded.end());
    TraceFields fields;
    for (auto &pr : readAtResidues(dir, n)) {
        auto it = byPrime.find(pr.first);
        if (it == byPrime.end())
            throw std::runtime_error("export: no traces for the field " + std::to_string(pr.first));
        fields.push_back(*it);
    }
    if (fields.size() != loaded.size())
        throw std::runtime_error("export: fields that are not in at-residues.json");
    writeTraceResidues(dir, n, fields);
    VerifyOrder V = verifyResidues(dir, n);
    printf("wrote %s/traces/n%d.tsv.gz: %zu fields x %zu partitions\n", dir.c_str(), n, V.fields, V.types);
    for (auto &line : V.checks)
        printf("  %s\n", line.c_str());
    return comparePublished(n, V.at);
}

void usage() {
    fprintf(stderr,
            "usage: atblocks run N [options] | atblocks plan N [options]\n"
            "       atblocks verify [--data DIR | --archive DIR] [--orders LIST]\n"
            "       atblocks traces N (--data DIR | --archive DIR | --dir RUNDIR) [--out FILE]\n"
            "       atblocks export N (--archive DIR | --dir RUNDIR) [--to DIR]\n"
            "see README.md\n");
}
}  // namespace

int main(int argc, char **argv) {
    if (argc < 2) {
        usage();
        return 1;
    }
    try {
        std::string cmd = argv[1];
        Options o = parse(argc, argv, 2);
        if (cmd == "run")
            return cmdRun(o);
        if (cmd == "plan")
            return cmdPlan(o);
        if (cmd == "verify")
            return cmdVerify(o);
        if (cmd == "traces")
            return cmdTraces(o);
        if (cmd == "export")
            return cmdExport(o);
        usage();
        return 1;
    } catch (const std::exception &e) {
        fprintf(stderr, "atblocks: %s\n", e.what());
        return 1;
    }
}
