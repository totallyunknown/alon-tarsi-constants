// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
#include <algorithm>
#include <atomic>
#include <condition_variable>
#include <cstdint>
#include <functional>
#include <mutex>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
// Admit the first fitting pending job, so a large waiting job does not leave
// capacity idle. The caller supplies explicit nonnegative workspace weights.
struct ATWorkQueueResult {
    uint64_t peak_reserved = 0;
    size_t completed = 0;
};
static ATWorkQueueResult at_weighted_jobs(const std::vector<int> &jobs, const std::vector<uint64_t> &weights,
                                          int workers, uint64_t budget,
                                          const std::function<void(int)> &body) {
    if (workers < 1 || !budget)
        throw std::runtime_error("weighted queue configuration");
    for (int id : jobs)
        if (id < 0 || size_t(id) >= weights.size() || weights[id] > budget)
            throw std::runtime_error("single end matrix workspace admission");
    std::vector<bool> pending(jobs.size(), true);
    size_t remaining = jobs.size(), active = 0;
    uint64_t reserved = 0;
    ATWorkQueueResult result;
    std::string error;
    std::mutex mutex;
    std::condition_variable changed;
    auto work = [&]() {
        for (;;) {
            int id = -1;
            uint64_t bytes = 0;
            {
                std::unique_lock<std::mutex> lock(mutex);
                changed.wait(lock, [&]() {
                    if (!error.empty() || !remaining)
                        return true;
                    for (size_t i = 0; i < jobs.size(); i++)
                        if (pending[i] && weights[jobs[i]] <= budget - reserved)
                            return true;
                    return false;
                });
                if (!error.empty() || !remaining)
                    return;
                for (size_t i = 0; i < jobs.size(); i++)
                    if (pending[i] && weights[jobs[i]] <= budget - reserved) {
                        id = jobs[i];
                        bytes = weights[id];
                        pending[i] = false;
                        remaining--;
                        break;
                    }
                if (id < 0)
                    throw std::runtime_error("weighted queue invariant");
                active++;
                reserved += bytes;
                result.peak_reserved = std::max(result.peak_reserved, reserved);
            }
            std::string failure;
            try {
                body(id);
            } catch (const std::exception &e) {
                failure = e.what();
            } catch (...) {
                failure = "unknown weighted worker failure";
            }
            {
                std::lock_guard<std::mutex> lock(mutex);
                active--;
                reserved -= bytes;
                if (failure.empty())
                    result.completed++;
                else if (error.empty())
                    error = failure;
            }
            changed.notify_all();
        }
    };
    std::vector<std::thread> pool;
    try {
        for (int i = 0; i < std::min<size_t>(workers, jobs.size()); i++)
            pool.emplace_back(work);
    } catch (...) {
        {
            std::lock_guard<std::mutex> lock(mutex);
            error = "weighted worker creation";
        }
        changed.notify_all();
        for (auto &t : pool)
            t.join();
        throw;
    }
    for (auto &t : pool)
        t.join();
    if (reserved || active)
        throw std::runtime_error("weighted reservation leak");
    if (!error.empty())
        throw std::runtime_error(error);
    return result;
}
