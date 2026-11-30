// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Budgeted lower-type windows.
#pragma once
#include "work_queue.hpp"
// Barriered, reusable weighted workers. One run at a time; failures drain active
// work before returning. No job retains references beyond its run barrier.
class ATGlobalPool {
    std::mutex mutex;
    std::condition_variable changed, finished;
    std::vector<std::thread> workers;
    bool stopping = false, running = false;
    size_t remaining = 0, active = 0, cursor = 0;
    uint64_t reserved = 0, budget = 0;
    std::vector<int> jobs;
    std::vector<uint64_t> weights;
    std::vector<bool> pending;
    std::function<void(int)> body;
    std::string failure;
    ATWorkQueueResult result;
    bool fitting() const {
        for (size_t i = cursor; i < jobs.size(); i++)
            if (pending[i] && weights[jobs[i]] <= budget - reserved)
                return true;
        return false;
    }
    void work() {
        for (;;) {
            int id = -1;
            uint64_t bytes = 0;
            {
                std::unique_lock<std::mutex> lock(mutex);
                changed.wait(
                    lock, [&] { return stopping || (running && failure.empty() && remaining && fitting()); });
                if (stopping)
                    return;
                for (size_t i = cursor; i < jobs.size(); i++)
                    if (pending[i] && weights[jobs[i]] <= budget - reserved) {
                        id = jobs[i];
                        bytes = weights[id];
                        pending[i] = false;
                        remaining--;
                        break;
                    }
                while (cursor < jobs.size() && !pending[cursor])
                    cursor++;
                active++;
                reserved += bytes;
                result.peak_reserved = std::max(result.peak_reserved, reserved);
            }
            std::string error;
            try {
                body(id);
            } catch (const std::exception &e) {
                error = e.what();
            } catch (...) {
                error = "global pool unknown failure";
            }
            {
                std::lock_guard<std::mutex> lock(mutex);
                active--;
                reserved -= bytes;
                if (error.empty())
                    result.completed++;
                else if (failure.empty()) {
                    failure = error;
                    remaining = 0;
                }
                if (!remaining && !active) {
                    running = false;
                    finished.notify_one();
                }
            }
            changed.notify_all();
        }
    }

  public:
    explicit ATGlobalPool(int count) {
        if (count < 1)
            throw std::runtime_error("global pool workers");
        try {
            for (int i = 0; i < count; i++)
                workers.emplace_back([this] { work(); });
        } catch (...) {
            close();
            throw;
        }
    }
    void close() {
        {
            std::lock_guard<std::mutex> lock(mutex);
            stopping = true;
        }
        changed.notify_all();
        for (auto &t : workers)
            if (t.joinable())
                t.join();
    }
    ~ATGlobalPool() { close(); }
    ATGlobalPool(const ATGlobalPool &) = delete;
    ATGlobalPool &operator=(const ATGlobalPool &) = delete;
    ATWorkQueueResult run(const std::vector<int> &input, const std::vector<uint64_t> &sizes, uint64_t limit,
                          const std::function<void(int)> &task) {
        std::unique_lock<std::mutex> lock(mutex);
        if (running || stopping || !limit)
            throw std::runtime_error("global pool state");
        for (int i : input)
            if (i < 0 || size_t(i) >= sizes.size() || sizes[i] > limit)
                throw std::runtime_error("single global matrix workspace admission");
        if (input.empty())
            return {};
        jobs = input;
        weights = sizes;
        pending.assign(input.size(), true);
        remaining = input.size();
        active = reserved = 0;
        cursor = 0;
        budget = limit;
        body = task;
        failure.clear();
        result = {};
        running = true;
        changed.notify_all();
        finished.wait(lock, [&] { return !running; });
        auto answer = result;
        auto error = failure;
        body = {};
        jobs.clear();
        weights.clear();
        pending.clear();
        if (reserved || active)
            throw std::runtime_error("global pool reservation leak");
        if (!error.empty())
            throw std::runtime_error(error);
        return answer;
    }
};
