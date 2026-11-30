// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Child processes with a watchdog, and work directories (see process.h).
#include "core/process.h"
#include "core/combinatorics.h"
#include <csignal>
#include <fcntl.h>
#include <filesystem>
#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libproc.h>
#endif

extern char **environ;

double residentBytesOf(int pid) {
#ifdef __APPLE__
    struct proc_taskinfo ti;
    if (proc_pidinfo(pid, PROC_PIDTASKINFO, 0, &ti, sizeof ti) == (int)sizeof ti)
        return (double)ti.pti_resident_size;
    return 0;
#else
    std::ifstream f("/proc/" + std::to_string(pid) + "/statm");
    long pages = 0, resident = 0;
    if (f >> pages >> resident)
        return (double)resident * (double)sysconf(_SC_PAGESIZE);
    return 0;
#endif
}

ChildResult runChild(const ChildProcess &child) {
    if (child.argv.empty())
        throw std::runtime_error("runChild: no program");
    std::vector<std::string> env;
    for (char **e = environ; *e; e++) {
        std::string s = *e;
        bool drop = false;
        for (auto &pre : child.dropEnvPrefixes)
            drop = drop || s.rfind(pre, 0) == 0;
        if (!drop)
            env.push_back(s);
    }
    env.insert(env.end(), child.env.begin(), child.env.end());
    std::vector<char *> cargv, cenv;
    for (auto &a : child.argv)
        cargv.push_back(const_cast<char *>(a.c_str()));
    cargv.push_back(nullptr);
    for (auto &a : env)
        cenv.push_back(const_cast<char *>(a.c_str()));
    cenv.push_back(nullptr);

    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_addopen(&fa, 1, child.log.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0644);
    posix_spawn_file_actions_adddup2(&fa, 1, 2);
    posix_spawnattr_t attr;
    posix_spawnattr_init(&attr);
    posix_spawnattr_setflags(&attr, POSIX_SPAWN_SETPGROUP);
    posix_spawnattr_setpgroup(&attr, 0);
    pid_t pid;
    double t0 = nowSeconds();
    int rc = posix_spawn(&pid, child.argv[0].c_str(), &fa, &attr, cargv.data(), cenv.data());
    posix_spawn_file_actions_destroy(&fa);
    posix_spawnattr_destroy(&attr);
    if (rc != 0)
        throw std::runtime_error("cannot start " + child.argv[0]);
    ChildResult r;
    int status = 0;
    double lastRss = 0;
    while (true) {
        if (waitpid(pid, &status, WNOHANG) == pid)
            break;
        double elapsed = nowSeconds() - t0;
        bool memory = false;
        if (child.rssLimitBytes > 0 && elapsed - lastRss >= 1.0) {
            lastRss = elapsed;
            double rss = residentBytesOf(pid);
            r.peakRssBytes = std::max(r.peakRssBytes, rss);
            memory = rss > child.rssLimitBytes;
        }
        if (memory || (child.timeoutSeconds > 0 && elapsed > child.timeoutSeconds)) {
            r.timedOut = !memory;
            r.memoryStopped = memory;
            kill(-pid, SIGTERM);
            for (int i = 0; i < 50 && waitpid(pid, &status, WNOHANG) != pid; i++)
                usleep(100000);
            kill(-pid, SIGKILL);
            waitpid(pid, &status, 0);
            break;
        }
        if (child.onWait)
            child.onWait(elapsed);
        usleep(20000);
    }
    r.seconds = nowSeconds() - t0;
    r.exitCode = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
    return r;
}

std::string makeWorkDir(const std::string &parent, const std::string &prefix) {
    std::string base = parent;
    if (base.empty()) {
        const char *t = getenv("TMPDIR");
        base = t && *t ? t : "/tmp";
    }
    std::filesystem::create_directories(base);
    std::string templ = base + "/" + prefix + "-XXXXXX";
    std::vector<char> buf(templ.begin(), templ.end());
    buf.push_back(0);
    if (!mkdtemp(buf.data()))
        throw std::runtime_error("cannot create a work directory under " + base);
    return std::string(buf.data());
}

void removeTree(const std::string &dir) {
    std::error_code ec;
    std::filesystem::remove_all(dir, ec);
}
