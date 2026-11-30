// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Packet runs of the optimized atblocks kernels (see jobs.h).
#include "atblocks/jobs.h"
#include "core/modular.h"
#include "core/sha256.h"
#include <sys/stat.h>

namespace atblocks {
namespace {
void require(bool ok, const std::string &what) {
    if (!ok)
        throw std::runtime_error("atblocks run: " + what);
}
bool exists(const std::string &path) {
    struct stat st;
    return stat(path.c_str(), &st) == 0;
}
struct Pause {};  // --max-new-jobs reached

std::map<std::string, double> numericFields(const Json &x) {
    std::map<std::string, double> m;
    for (auto &kv : x.obj)
        if (kv.second.type == Json::Int)
            m[kv.first] = (double)kv.second.i;
        else if (kv.second.type == Json::Real)
            m[kv.first] = kv.second.r;
    return m;
}

class Controller {
  public:
    Controller(const PacketOptions &o, PacketRun &R) : o_(o), R_(R) {}
    void run();

  private:
    const PacketOptions &o_;
    PacketRun &R_;
    std::string configuration_;
    PacketField *field_ = nullptr;
    unsigned long long rss_ = 0;

    Json configurationBinding();
    void visit(uint64_t prime, const JobIds &ids);
    void absorb(const Json &x, const Catalogue &expected, JobRecord &rec);
    void finishField(PacketField &f);
};

Json Controller::configurationBinding() {
    const RunOptions &r = o_.run;
    Json b = Json::object();
    b.set("n", Json::number((int64_t)R_.n));
    b.set("kernel", Json::text(kernelName(R_.kind)));
    std::vector<int64_t> primes(R_.primes.begin(), R_.primes.end());
    b.set("primes", Json::integers(primes));
    b.set("threads", Json::number((int64_t)r.threads));
    b.set("rss", Json::number((int64_t)rss_));
    b.set("seconds", Json::number((int64_t)r.seconds));
    b.set("batch_size", Json::number((int64_t)o_.batchSize));
    b.set("workspace", Json::number((int64_t)std::min<unsigned long long>(6000000000ull, rss_ / 3)));
    b.set("cache_gb", Json::real(r.cacheGb));
    b.set("no_blas", Json::boolean(r.noBlas));
    b.set("binary_sha256", Json::text(sha256File(kernelPath(r, R_.kind))));
    // production options: the kernel's switches after plan, output and time limit, and its environment
    ChildProcess sample = kernelProcess(R_.kind, R_.n, "", "", 0, r);
    std::string options;
    for (size_t k = 3; k < sample.argv.size(); k++)
        options += sample.argv[k] + " ";
    for (auto &e : sample.env)
        options += e + "\n";
    b.set("options_sha256", Json::text(sha256Hex(options)));
    b.set("input_sha256", Json::text(sha256Hex(exportTower(R_.whole, -1))));
    b.set("driver", Json::text("atblocks packets, version 1"));
    return b;
}

void Controller::absorb(const Json &x, const Catalogue &expected, JobRecord &rec) {
    auto traces = validateTraces(x, R_.n, expected, R_.kind);
    const Json *at = x.find("AT_residue");
    if (at && !at->isNull())
        fieldResidue(x, R_.n, expected, R_.kind);
    for (auto &kv : traces) {
        auto ins = field_->traces.emplace(kv.first, kv.second);
        require(ins.second || ins.first->second == kv.second, "conflicting duplicate trace");
    }
    if (const Json *orbits = x.find("orbits"))
        for (size_t i = 0; i < orbits->size(); i++) {
            const Json &z = orbits->at(i);
            field_->orbits[unpack((uint64_t)z["nu"].integer(), 5)] = z;
            Json light = Json::object();
            for (auto &kv : z.obj)
                if (kv.first != "pivots")
                    light.set(kv.first, kv.second);
            rec.orbits.push_back(light);
        }
    rec.counters = numericFields(x);
    rec.types = traces.size();
}

void Controller::visit(uint64_t prime, const JobIds &ids) {
    JobFolder f = jobFolder(R_.workDir, prime, ids);
    TowerPlan plan = jobPlan(R_.whole, ids);
    std::string text = exportJobPlan(plan);
    {
        std::ofstream p(f.plan + ".tmp");
        p << text;
        if (!p)
            throw std::runtime_error("cannot write " + f.plan);
    }
    rename((f.plan + ".tmp").c_str(), f.plan.c_str());
    Catalogue expected = towerCatalogue(plan);
    Json binding = jobBinding(configuration_, prime, ids, sha256Hex(text));
    JobRecord rec;
    rec.prime = prime;
    rec.ids = ids;
    rec.key = jobKey(ids);
    rec.inventory = planInventory(plan);
    ReceiptState st = readReceipt(f, binding);
    switch (st.state) {
    case JobState::Complete:
        absorb(readJson(f.output), expected, rec);
        rec.status = "complete";
        rec.seconds = st.receipt["seconds"].type == Json::Real ? st.receipt["seconds"].r : 0;
        R_.completedJobs++;
        R_.jobs.push_back(rec);
        return;
    case JobState::Split:
        for (auto &c : st.children)
            visit(prime, c);
        return;
    case JobState::Failed:
        throw std::runtime_error("atblocks run: failed singleton or unexpected failure: " + f.receipt);
    case JobState::Interrupted:
        throw std::runtime_error("atblocks run: unreceipted attempt in " + f.dir +
                                 "; inspect it and remove the folder before restarting");
    case JobState::New:
        break;
    }
    if (o_.estimate) {
        rec.status = "planned";
        rec.types = plan.end.size();
        R_.jobs.push_back(rec);
        return;
    }
    if (o_.maxNewJobs >= 0 && R_.newJobs >= o_.maxNewJobs)
        throw Pause();
    RunOptions run = o_.run;
    if (run.cacheGb > 0) {
        run.cacheDir = R_.workDir + "/cache-p" + std::to_string(prime);
        mkdir(run.cacheDir.c_str(), 0755);
    }
    ChildProcess process = kernelProcess(R_.kind, R_.n, f.plan, f.output, prime, run);
    process.log = f.log;
    writeLaunch(f, binding, process);
    R_.newJobs++;
    fprintf(stderr, "  [atblocks] p = %llu, job %s: %zu end types, %zu basis nodes, largest rank %lld ...\n",
            (unsigned long long)prime, rec.key.c_str(), plan.end.size(), plan.nodes.size(),
            (long long)rec.inventory.maxRank);
    KernelAttempt a = attemptKernel(process, R_.kind, prime);
    std::string outputSha = a.hasOutput ? sha256File(f.output) : "";
    rec.fresh = true;
    rec.seconds = a.child.seconds;
    R_.kernelSeconds += a.child.seconds;
    std::vector<JobIds> children;
    bool stopped = a.child.timedOut || a.child.memoryStopped;
    bool complete = a.child.exitCode == 0 && !stopped && a.hasOutput && a.output.has("status") &&
                    a.output["status"].type == Json::String && a.output["status"].str() == "complete";
    if (complete) {
        absorb(a.output, expected, rec);
        if (a.output.has("peak_rss_bytes"))
            require((unsigned long long)a.output["peak_rss_bytes"].integer() <= rss_,
                    "native memory limit exceeded");
        rec.status = "complete";
    } else {
        const Json *reason = a.hasOutput ? a.output.find("reason") : nullptr;
        rec.reason = reason && reason->type == Json::String ? reason->str() : "";
        if (a.child.timedOut)
            rec.reason += (rec.reason.empty() ? "" : "; ") + std::string("external watchdog");
        if (a.child.memoryStopped)
            rec.reason += (rec.reason.empty() ? "" : "; ") + std::string("external memory guard");
        bool resource = resourceStop(rec.reason, stopped);
        if (a.hasOutput)
            rec.counters = numericFields(a.output);
        try {  // how far the kernel got (its progress file)
            Json pr = readJson(f.output + ".progress.json");
            char b[256];
            snprintf(b, sizeof b,
                     "; stopped in phase %lld after bases %lld/%lld, rows %lld/%lld, types %lld/%lld",
                     (long long)pr["phase"].integer(), (long long)pr["bases_done"].integer(),
                     (long long)pr["bases_planned"].integer(), (long long)pr["rows_done"].integer(),
                     (long long)pr["rows_planned"].integer(), (long long)pr["types_done"].integer(),
                     (long long)pr["types_planned"].integer());
            rec.reason += b;
        } catch (std::exception &) {
        }
        if (resource && R_.n >= 15 && ids.size() > 1) {
            size_t mid = ids.size() / 2;
            children = {JobIds(ids.begin(), ids.begin() + (long)mid),
                        JobIds(ids.begin() + (long)mid, ids.end())};
            rec.status = "split";
        } else
            rec.status = "failed";
    }
    saveJson(f.receipt, makeReceipt(binding, a, outputSha, rec.status, children));
    fprintf(stderr, "  [atblocks] p = %llu, job %s: %s, %zu end types, %.1f s, peak RSS %.2f GB\n",
            (unsigned long long)prime, rec.key.c_str(), rec.status.c_str(), plan.end.size(), a.child.seconds,
            rec.counters.count("peak_rss_bytes") ? rec.counters["peak_rss_bytes"] / 1e9 : 0.0);
    R_.jobs.push_back(rec);
    if (rec.status == "complete")
        R_.completedJobs++;
    else if (rec.status == "split")
        for (auto &c : children)
            visit(prime, c);
    else
        throw std::runtime_error("atblocks run: kernel job failed (" + rec.reason + "): " + f.receipt);
}

void Controller::finishField(PacketField &f) {
    require(f.traces.size() == R_.catalogue.size(), "incomplete whole-field coverage");
    for (auto &kv : R_.catalogue)
        require(f.traces.count(kv.first), "incomplete whole-field coverage");
    auto nd = normalized(f.traces, R_.n, R_.catalogue, R_.kind);
    mpz_class P((unsigned long)f.prime);
    f.residue = modNonneg(nd.first * invMod(nd.second, P), P).get_ui();
    // module-PRIME.json in the archive format, checked again by the field validation
    Json m = Json::object();
    m.set("n", Json::number((int64_t)R_.n));
    m.set("prime", Json::number((int64_t)f.prime));
    m.set("status", Json::text("complete"));
    m.set("AT_residue", Json::number((int64_t)f.residue));
    m.set("shape_bits", Json::number(5));
    Json blocks = Json::array();
    int d = R_.n / 2;
    for (auto &kv : f.traces) {
        Json b = Json::object();
        b.set("nu", Json::number((int64_t)pack(kv.first, 5)));
        b.set("trace", Json::number((int64_t)kv.second));
        if (R_.kind == Kernel::Even)
            b.set("computed_from", Json::number((int64_t)pack(orbitRepresentative(kv.first, R_.n), 5)));
        blocks.push(b);
    }
    m.set("blocks", blocks);
    if (R_.kind == Kernel::Even) {
        m.set("formulation", Json::text("even_jackson_restricted_J"));
        m.set("kernel_exponent", Json::number((int64_t)R_.n));
        m.set("coefficient_exponent", Json::number((int64_t)R_.n - 1));
        m.set("coefficient_mask", Json::text("J-I"));
        m.set("trace_kind", Json::text("J"));
        m.set("geometry", Json::integers({d, d}));
        Json orbits = Json::array();
        for (auto &kv : f.orbits)
            orbits.push(kv.second);
        m.set("orbits", orbits);
        mpz_class s = 0;
        for (auto &kv : f.traces)
            s += R_.catalogue.at(kv.first).weight * mpz_class(std::to_string(kv.second));
        m.set("weighted_J_sum_residue", Json::number(modNonneg(s, P)));
    }
    require(fieldResidue(m, R_.n, R_.catalogue, R_.kind) == f.residue, "module normalization");
    saveJson(R_.workDir + "/module-" + std::to_string(f.prime) + ".json", m);
    f.complete = true;
}

void Controller::run() {
    rss_ = (unsigned long long)(o_.run.ramGb * 1e9);
    RunLock lock(R_.workDir);
    configuration_ = bindConfiguration(R_.workDir, configurationBinding());
    std::string cache = R_.workDir + "/whole-plan.txt";
    if (R_.kind == Kernel::Even && !o_.workDir.empty() && !exists(cache)) {  // see runPackets
        {
            std::ofstream f(cache + ".tmp");
            f << exportTower(R_.whole, -1);
            if (!f)
                throw std::runtime_error("cannot write " + cache);
        }
        rename((cache + ".tmp").c_str(), cache.c_str());
    }
    try {
        for (uint64_t p : R_.primes) {
            R_.fields.push_back(PacketField());
            field_ = &R_.fields.back();
            field_->prime = p;
            for (auto &ids : R_.groups) {
                visit(p, ids);
            }
            if (o_.estimate) {
                R_.status = "estimate";
                return;  // one field shows the jobs; nothing is written but the plans
            }
            if (o_.targets.empty())
                finishField(*field_);
        }
    } catch (Pause &) {
        R_.status = "bounded_pause";
        Json s = Json::object();
        s.set("status", Json::text("bounded_pause"));
        s.set("new_jobs", Json::number((int64_t)R_.newJobs));
        s.set("completed_jobs", Json::number((int64_t)R_.completedJobs));
        s.set("integer_AT_computed", Json::boolean(false));
        saveJson(R_.workDir + "/status.json", s);
        return;
    }
    if (!o_.targets.empty())
        R_.status = "target_complete";
    else if (o_.prime)
        R_.status = "complete_single_modulus";
    else {
        std::vector<std::pair<uint64_t, uint64_t>> pairs;
        for (auto &f : R_.fields)
            pairs.push_back({f.prime, f.residue});
        R_.crt = reconstruct(R_.n, pairs);
        R_.integer = true;
        R_.status = "complete";
    }
    Json s = Json::object();
    s.set("status", Json::text(R_.status));
    s.set("new_jobs", Json::number((int64_t)R_.newJobs));
    s.set("completed_jobs", Json::number((int64_t)R_.completedJobs));
    s.set("integer_AT_computed", Json::boolean(R_.integer));
    if (R_.integer)
        s.set("AT", Json::number(R_.crt.at));
    saveJson(R_.workDir + "/status.json", s);
}
}  // namespace

TowerPlan packetWholePlan(int n, Kernel kind) {
    require(kind != Kernel::Reference, "packet runs use the optimized kernels");
    require((kind == Kernel::Odd) == (n % 2 == 1), "the odd kernel needs odd n, the even kernel even n");
    TowerPlan t = fullTower(n);
    return kind == Kernel::Even ? restrictedPlan(t) : t;
}

PacketRun runPackets(const PacketOptions &o) {
    PacketRun R;
    R.n = o.n;
    R.kind = o.kind;
    require(o.n >= 3 && o.n <= 16, "supported orders 3..16");
    require(o.kind != Kernel::Reference, "packet runs use the optimized kernels");
    require((o.kind == Kernel::Odd) == (o.n % 2 == 1), "the odd kernel needs odd n, the even kernel even n");
    require(o.batchSize > 0, "--batch-size must be positive");
    require(o.n >= 15 || o.prime, "below 15 the optimized kernels are single-field controls (give --prime)");
    if (o.prime) {
        require(isPrime(o.prime) && o.prime > 58957 && o.prime < 65536,
                "optimized prime range is 58957 < p < 65536");
        R.primes = {o.prime};
    } else {
        FieldSchedule s = fieldSchedule(o.n);
        R.primes = s.primary;
        R.primes.push_back(s.control);
    }
    require(o.resume || o.workDir.empty() || !exists(o.workDir + "/configuration.json"),
            "the work directory " + o.workDir + " holds a run; continue it with --resume");
    require(!o.resume || !o.workDir.empty(), "--resume needs --work DIR");
    double t0 = nowSeconds();
    // even kernel: the whole Jackson plan is cached in the run directory and used again when its SHA-256 is
    // the one bound in configuration.json (and it exports to the same text)
    std::string cache = o.workDir.empty() || o.kind != Kernel::Even ? "" : o.workDir + "/whole-plan.txt";
    bool cached = false;
    if (!cache.empty() && exists(cache) && exists(o.workDir + "/configuration.json")) {
        std::string text = readFileText(cache);
        if (sha256Hex(text) == readJson(o.workDir + "/configuration.json")["input_sha256"].str()) {
            R.whole = parseJacksonTower(text);
            cached = exportTower(R.whole, -1) == text;
        }
    }
    if (!cached)
        R.whole = packetWholePlan(o.n, o.kind);
    R.wholeCached = cached;
    R.catalogue = towerCatalogue(R.whole);
    R.wholeInventory = planInventory(R.whole);
    if (o.targets.empty())
        R.groups = packetSchedule(R.whole, o.batchSize);
    else
        for (auto &nu : o.targets) {
            JobIds job = targetJob(R.whole, nu);
            if (std::find(R.groups.begin(), R.groups.end(), job) == R.groups.end())
                R.groups.push_back(job);
        }
    R.planSeconds = nowSeconds() - t0;
    R.workDir = o.workDir.empty() ? makeWorkDir("", "atblocks-n" + std::to_string(o.n)) : o.workDir;
    Controller(o, R).run();
    if (o.workDir.empty() && !o.keep && R.status != "bounded_pause")
        removeTree(R.workDir);
    return R;
}
}  // namespace atblocks
