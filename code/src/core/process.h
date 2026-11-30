// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Child processes and work directories: a program started with its own environment and log file, watched by a
// wall-clock watchdog (SIGTERM to its process group, SIGKILL after 5 s). Used for the native atblocks
// kernels.
#include "core/common.h"

struct ChildProcess {
    std::vector<std::string> argv;               // argv[0]: path of the executable
    std::vector<std::string> dropEnvPrefixes;    // inherited variables with these prefixes are removed
    std::vector<std::string> env;                // "NAME=value", added after the inherited environment
    std::string log;                             // stdout and stderr go to this file
    double timeoutSeconds = 0;                   // 0: no watchdog
    double rssLimitBytes = 0;                    // 0: no memory guard; else the child's resident memory,
                                                 // polled every second, stops it like the watchdog
    std::function<void(double elapsed)> onWait;  // called about every 20 ms while the child runs
};

struct ChildResult {
    int exitCode = 0;  // -1 if the child did not exit normally
    bool timedOut = false;
    bool memoryStopped = false;  // stopped by the memory guard
    double peakRssBytes = 0;     // largest resident memory seen by the guard (0 without guard)
    double seconds = 0;
};

// resident memory of a process in bytes (0 if unknown)
double residentBytesOf(int pid);
// Starts the child in its own process group and waits for it; throws if it cannot be started.
ChildResult runChild(const ChildProcess &child);

// A fresh directory PARENT/PREFIX-XXXXXX (PARENT empty: $TMPDIR or /tmp).
std::string makeWorkDir(const std::string &parent, const std::string &prefix);
// Removes a directory tree; errors are ignored.
void removeTree(const std::string &dir);
