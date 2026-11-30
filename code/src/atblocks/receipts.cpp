// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Hash-bound receipts of the atblocks kernel jobs (see receipts.h).
#include "atblocks/receipts.h"
#include "core/sha256.h"
#include <fcntl.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

namespace atblocks {
namespace {
bool exists(const std::string &path) {
    struct stat st;
    return stat(path.c_str(), &st) == 0;
}
void makeDirs(const std::string &dir) {
    std::string cur;
    std::stringstream ss(dir);
    std::string part;
    if (!dir.empty() && dir[0] == '/')
        cur = "/";
    while (std::getline(ss, part, '/')) {
        if (part.empty())
            continue;
        cur += part + "/";
        if (mkdir(cur.c_str(), 0755) != 0 && errno != EEXIST)
            throw std::runtime_error("cannot create " + cur);
    }
}
Json idsJson(const JobIds &ids) {
    return Json::integers(ids);
}
JobIds idsOf(const Json &j) {
    JobIds ids;
    for (size_t k = 0; k < j.size(); k++)
        ids.push_back(j.intAt(k));
    return ids;
}
}  // namespace

std::string canonicalHash(const Json &v) {
    return sha256Hex(jsonText(v, true, -1));
}

std::string bindConfiguration(const std::string &dir, const Json &binding) {
    makeDirs(dir);
    std::string path = dir + "/configuration.json";
    if (exists(path)) {
        if (readJson(path) != binding)
            throw std::runtime_error("atblocks run: configuration changed (" + path +
                                     "); use a new work directory");
    } else
        saveJson(path, binding);
    return canonicalHash(binding);
}

JobFolder jobFolder(const std::string &work, uint64_t prime, const JobIds &ids) {
    JobFolder f;
    f.dir = work + "/p" + std::to_string(prime) + "/" + jobKey(ids);
    makeDirs(f.dir);
    f.plan = f.dir + "/plan.txt";
    f.launch = f.dir + "/launch.json";
    f.output = f.dir + "/output.json";
    f.receipt = f.dir + "/receipt.json";
    f.log = f.dir + "/native.log";
    return f;
}

Json jobBinding(const std::string &configuration, uint64_t prime, const JobIds &ids,
                const std::string &planSha) {
    Json b = Json::object();
    b.set("configuration", Json::text(configuration));
    b.set("prime", Json::number((int64_t)prime));
    b.set("ids", idsJson(ids));
    b.set("plan_sha256", Json::text(planSha));
    return b;
}

ReceiptState readReceipt(const JobFolder &f, const Json &binding) {
    ReceiptState s;
    if (!exists(f.receipt)) {
        if (exists(f.output) || exists(f.launch))
            s.state = JobState::Interrupted;
        return s;
    }
    s.receipt = readJson(f.receipt);
    if (s.receipt["binding"] != binding)
        throw std::runtime_error("atblocks run: receipt binding changed (" + f.receipt + ")");
    std::string status = s.receipt["status"].str();
    if (status == "complete") {
        if (!exists(f.output) || sha256File(f.output) != s.receipt["output_sha256"].str())
            throw std::runtime_error("atblocks run: completed output changed (" + f.output + ")");
        s.state = JobState::Complete;
    } else if (status == "split") {
        const Json &ch = s.receipt["children"];
        for (size_t k = 0; k < ch.size(); k++)
            s.children.push_back(idsOf(ch.at(k)));
        s.state = JobState::Split;
    } else
        s.state = JobState::Failed;
    return s;
}

void writeLaunch(const JobFolder &f, const Json &binding, const ChildProcess &process) {
    Json l = Json::object();
    l.set("binding", binding);
    Json cmd = Json::array();
    for (auto &a : process.argv)
        cmd.push(Json::text(a));
    l.set("command", cmd);
    Json env = Json::object();
    for (auto &e : process.env) {
        size_t eq = e.find('=');
        env.set(e.substr(0, eq), Json::text(e.substr(eq + 1)));
    }
    l.set("environment", env);
    l.set("started_unix", Json::real((double)time(nullptr)));
    saveJson(f.launch, l);
}

bool resourceStop(const std::string &reason, bool timedOut) {
    if (timedOut)
        return true;
    std::string r = reason;
    for (char &c : r)
        c = (char)tolower((unsigned char)c);
    for (const char *w : {"rss", "memory", "budget", "workspace", "reservation", "payload", "admission",
                          "bad_alloc", "time", "deadline"})
        if (r.find(w) != std::string::npos)
            return true;
    return false;
}

Json makeReceipt(const Json &binding, const KernelAttempt &a, const std::string &outputSha,
                 const std::string &status, const std::vector<JobIds> &children) {
    Json r = Json::object();
    r.set("binding", binding);
    r.set("returncode", Json::number((int64_t)a.child.exitCode));
    r.set("external_stop", a.child.timedOut        ? Json::text("TimeoutExpired")
                           : a.child.memoryStopped ? Json::text("MemoryGuard")
                                                   : Json());
    if (a.child.peakRssBytes > 0)
        r.set("guard_peak_rss_bytes", Json::number((int64_t)a.child.peakRssBytes));
    r.set("seconds", Json::real(a.child.seconds));
    r.set("output_sha256", outputSha.empty() ? Json() : Json::text(outputSha));
    const Json *reason = a.hasOutput ? a.output.find("reason") : nullptr;
    r.set("reason", reason ? *reason : Json());
    r.set("status", Json::text(status));
    if (!children.empty()) {
        Json ch = Json::array();
        for (auto &c : children)
            ch.push(idsJson(c));
        r.set("children", ch);
    }
    return r;
}

RunLock::RunLock(const std::string &dir) {
    makeDirs(dir);
    std::string path = dir + "/run.lock";
    fd_ = open(path.c_str(), O_CREAT | O_RDWR | O_APPEND, 0644);
    if (fd_ < 0)
        throw std::runtime_error("cannot open " + path);
    if (flock(fd_, LOCK_EX | LOCK_NB) != 0) {
        close(fd_);
        fd_ = -1;
        throw std::runtime_error("atblocks run: " + dir + " is in use by another run (run.lock)");
    }
}
RunLock::~RunLock() {
    if (fd_ >= 0) {
        flock(fd_, LOCK_UN);
        close(fd_);
    }
}
}  // namespace atblocks
