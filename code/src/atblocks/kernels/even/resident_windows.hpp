// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Packed closing inputs retired after unpacking.
// Separate receiver workspace.
// A window contains complete z tables. Planning uses current selections only;
// residue values and dense pair offsets are allocated only after admission.
struct GlobalWindowZ {
    CoarseGroup cache;
    std::vector<GlobalRequest> requests;
    int rank = 0;
    W bytes = 0, max_product_work = 0, max_receiver_work = 0, pairs = 0;
};
#include "window_consume.hpp"
static GlobalWindowZ global_plan_z(int zid, const std::vector<std::pair<int, int>> &refs,
                                   const std::vector<GlobalSide> &sides) {
    GlobalWindowZ z;
    auto &c = z.cache;
    c.zid = zid;
    z.rank = whole_jobs.at(whole_ids.at({zid, false})).form.diagonal.size();
    if (!z.rank)
        return z;
    for (size_t k = 0; k < refs.size();) {
        size_t first = k;
        int sid = refs[k].first;
        while (k < refs.size() && refs[k].first == sid)
            k++;
        z.requests.push_back({sid, first, k});
    }
    for (auto ref : refs) {
        const auto &loc = sides[ref.first].locs[ref.second];
        c.tokens.push_back(loc.original < 0 ? loc.rid : -1 - loc.original);
    }
    std::sort(c.tokens.begin(), c.tokens.end());
    c.tokens.erase(std::unique(c.tokens.begin(), c.tokens.end()), c.tokens.end());
    int count = c.tokens.size();
    c.dims.resize(count);
    c.right.resize(count);
    std::vector<bool> live(count);
    for (int a = 0; a < count; a++) {
        int token = c.tokens[a], source = token >= 0 ? rows.at(token).source : -1 - token;
        c.index.emplace(token, a);
        c.dims[a] = compact_width(token);
        int rows_present = 0;
        if (token >= 0) {
            auto f = compose_ids.find({token, zid, false});
            if (f == compose_ids.end())
                throw std::runtime_error("window composed dependency");
            rows_present = compose_jobs[f->second].shared.r;
        } else {
            auto f = hodge_shared.find({source, zid});
            if (f != hodge_shared.end())
                rows_present = f->second.r;
        }
        if (rows_present && rows_present != z.rank)
            throw std::runtime_error("window unexpected nonzero factor rank");
        live[a] = rows_present == z.rank;
        if (live[a]) {
            if (!factor_spool_enabled) {
                auto v = coarse_view(token, zid);
                if (v.r != z.rank || v.c != c.dims[a])
                    throw std::runtime_error("window factor dimensions");
            }
        } else
            coarse_dead_tokens++;
    }
    std::vector<uint8_t> needed(W(count) * count);
    for (auto &req : z.requests) {
        std::vector<int> slots;
        if (receiver_enabled) {
            const auto &side = sides[req.sid];
            auto bound = at_receiver_bound(nodes[side.node].nu, nodes[zid].nu, nodes[side.node].d,
                                           side.locs.size(), req.end - req.begin);
            if (2 * bound.box * bound.group + bound.group * bound.group > entry_limit)
                throw std::runtime_error("receiver Gram entry admission");
            req.workspace = bound.bytes;
            z.max_receiver_work = std::max(z.max_receiver_work, req.workspace);
            receiver_largest_weight = std::max(receiver_largest_weight, req.workspace);
            receiver_box_peak = std::max(receiver_box_peak, bound.box);
            receiver_parent_peak = std::max(receiver_parent_peak, bound.parents);
            receiver_group_peak = std::max(receiver_group_peak, bound.group);
        }
        for (size_t k = req.begin; k < req.end; k++) {
            const auto &loc = sides[req.sid].locs[refs[k].second];
            slots.push_back(c.index.at(loc.original < 0 ? loc.rid : -1 - loc.original));
        }
        for (size_t i = 0; i < slots.size(); i++)
            for (size_t j = 0; j <= i; j++) {
                int a = slots[i], b = slots[j];
                if (a > b)
                    std::swap(a, b);
                needed[W(a) * count + b] = 1;
            }
    }
    for (int a = 0; a < count; a++) {
        for (int b = a; b < count; b++)
            if (needed[W(a) * count + b] && live[a] && live[b]) {
                c.entries += W(c.dims[a]) * c.dims[b];
                c.right[a].push_back(b);
                z.pairs++;
            }
        z.max_product_work = std::max(z.max_product_work, global_row_weight(c, z.rank, a));
    }
    z.bytes = 2 * c.entries + 8 * W(count) * count;
    if (receiver_enabled && c.entries)
        receiver_planned_groups += z.requests.size();
    return z;
}
#include "spool_gates.hpp"
static void global_window_run(ATGlobalPool &pool, std::vector<GlobalWindowZ> &window,
                              const std::vector<std::vector<std::pair<int, int>>> &byz,
                              std::vector<GlobalSide> &sides, const std::vector<uint64_t> &end_weights,
                              W table) {
    if (window.empty())
        return;
    check();
    W free = resident_window_free();
    if (table >= free)
        throw std::runtime_error("resident table admission");
    W workbudget = free - table;
    double planned_at = elapsed();
    std::vector<std::pair<int, int>> tasks;
    std::vector<uint64_t> product_weights;
    std::vector<std::vector<std::pair<int, int>>> receivers(sides.size());
    std::vector<int> zids;
    W pairs = 0;
    for (size_t j = 0; j < window.size(); j++) {
        auto &z = window[j];
        auto &c = z.cache;
        int count = c.tokens.size();
        zids.push_back(c.zid);
        pairs += z.pairs;
        c.offsets.assign(W(count) * count, UINT64_MAX);
        W offset = 0;
        for (int a = 0; a < count; a++) {
            for (int b : c.right[a]) {
                c.offsets[W(a) * count + b] = c.offsets[W(b) * count + a] = offset;
                offset += W(c.dims[a]) * c.dims[b];
            }
            if (!c.right[a].empty()) {
                tasks.push_back({j, a});
                product_weights.push_back(global_row_weight(c, z.rank, a));
            }
        }
        if (offset != c.entries)
            throw std::runtime_error("window table layout");
        c.narrow.resize(c.entries);
        if (c.offsets.capacity() != W(count) * count || c.narrow.capacity() != c.entries)
            throw std::runtime_error("window table capacity");
        for (size_t r = 0; r < z.requests.size(); r++)
            receivers[z.requests[r].sid].push_back({j, r});
    }
    std::vector<int> product_jobs(tasks.size());
    std::iota(product_jobs.begin(), product_jobs.end(), 0);
    std::vector<int> receiver_jobs;
    std::vector<uint64_t> receiver_weights(sides.size());
    for (int sid = 0; sid < int(receivers.size()); sid++)
        if (!receivers[sid].empty()) {
            receiver_jobs.push_back(sid);
            receiver_old_largest_weight = std::max<W>(receiver_old_largest_weight, end_weights[sid / 2]);
            if (receiver_enabled) {
                for (auto [j, r] : receivers[sid])
                    receiver_weights[sid] = std::max(receiver_weights[sid], window[j].requests[r].workspace);
            } else
                receiver_weights[sid] = end_weights[sid / 2];
        }
    global_planning_seconds += elapsed() - planned_at;
    double start = elapsed();
    W before_terms = coarse_product_terms.load();
    auto products = pool.run(product_jobs, product_weights, workbudget, [&](int task) {
        reset_work();
        auto [j, a] = tasks[task];
        auto &z = window[j];
        global_build_row(z.cache, whole_jobs.at(whole_ids.at({z.cache.zid, false})).form.diagonal, a);
        reset_work();
    });
    resident_window_peak(table, products.peak_reserved);
    double product_seconds = elapsed() - start;
    global_products_seconds += product_seconds;
    global_reserved_peak =
        std::max<W>(global_reserved_peak, global_retained + table + products.peak_reserved);
    start = elapsed();
    W before_reads = coarse_reads.load();
    auto distributed = pool.run(receiver_jobs, receiver_weights, workbudget, [&](int sid) {
        reset_work();
        end_gate_stats = {};
        gram_gate_stats = {};
        auto &s = sides[sid];
        std::vector<int> owner;
        if (!receiver_enabled)
            owner.assign(nodes[s.node].branches.size(), -1);
        for (auto [j, index] : receivers[sid]) {
            check();
            const auto &z = window[j];
            const auto &req = z.requests[index];
            const auto &refs = byz[z.cache.zid];
            std::vector<int> group;
            group.reserve(req.end - req.begin);
            for (size_t k = req.begin; k < req.end; k++)
                group.push_back(refs[k].second);
            Matrix C =
                spool_gate_zid == z.cache.zid
                    ? spool_gate_read(sid, z.cache.zid, s.locs.size())
                    : (receiver_enabled ? receiver_gram_gate(nodes[s.node], s.locs, group, z.cache.zid)
                                        : upward_gram_gate(nodes[s.node], s.locs, group, z.cache.zid, owner));
            symmetric_check(C);
            global_accumulate(s, z.cache, group, C);
        }
        collect_end_gate_stats();
        collect_gram_gate_stats();
        reset_work();
    });
    resident_window_peak(table, distributed.peak_reserved);
    double distribution_seconds = elapsed() - start;
    global_distribution_seconds += distribution_seconds;
    global_reserved_peak =
        std::max<W>(global_reserved_peak, global_retained + table + distributed.peak_reserved);
    global_table_peak = std::max(global_table_peak, table);
    global_z_count += window.size();
    global_pair_count += pairs;
    std::ostringstream report;
    report << "{\"zids\":";
    array(report, zids);
    report << ",\"table_bytes\":" << table << ",\"pairs\":" << pairs << ",\"product_jobs\":" << tasks.size()
           << ",\"receiver_jobs\":" << receiver_jobs.size()
           << ",\"live_input_bytes\":" << resident_input_bytes() << ",\"work_budget\":" << workbudget
           << ",\"product_work_peak\":" << products.peak_reserved
           << ",\"receiver_work_peak\":" << distributed.peak_reserved
           << ",\"product_terms\":" << coarse_product_terms.load() - before_terms
           << ",\"reads\":" << coarse_reads.load() - before_reads
           << ",\"product_seconds\":" << product_seconds
           << ",\"distribution_seconds\":" << distribution_seconds << '}';
    global_window_reports.push_back(report.str());
    double released_at = elapsed();
    if (!factor_spool_hold_inputs)
        window_consume_finish(window);
    std::vector<GlobalWindowZ>().swap(window);
    global_table_release_seconds += elapsed() - released_at;
    resident_relief("after_window");
}
#include "spool_windows.hpp"
static void global_windows(ATGlobalPool &pool, const std::vector<std::vector<std::pair<int, int>>> &byz,
                           std::vector<GlobalSide> &sides, const std::vector<uint64_t> &weights, W maxwork) {
    if (factor_spool_enabled) {
        factor_spool_windows(pool, byz, sides, weights, maxwork);
        return;
    }
    if (!receiver_enabled && maxwork > resident_window_free())
        throw std::runtime_error("window base admission");
    W basework = receiver_enabled ? 0 : maxwork;
    W cap = std::min(global_table_limit, resident_window_free() - basework), bytes = 0;
    std::vector<GlobalWindowZ> window;
    for (int zid = 0; zid < int(byz.size()); zid++)
        if (!byz[zid].empty()) {
            check();
            double planned_at = elapsed();
            auto z = global_plan_z(zid, byz[zid], sides);
            global_planning_seconds += elapsed() - planned_at;
            if (!z.cache.entries)
                continue;
            W reserve = std::max(receiver_enabled ? z.max_receiver_work : maxwork, z.max_product_work);
            if (z.bytes > global_table_limit || reserve > resident_window_free() ||
                z.bytes > resident_window_free() - reserve)
                throw std::runtime_error("window single table admission");
            // No numeric table storage is allocated in the pending candidate.
            W nextcap = std::min(cap, resident_window_free() - reserve);
            if (!window.empty() && (bytes > nextcap || z.bytes > nextcap - bytes ||
                                    (global_window_limit && window.size() >= size_t(global_window_limit)))) {
                global_window_run(pool, window, byz, sides, weights, bytes);
                bytes = 0;
                cap = std::min(global_table_limit, resident_window_free() - basework);
                nextcap = std::min(cap, resident_window_free() - reserve);
            }
            if (bytes > nextcap || z.bytes > nextcap - bytes)
                throw std::runtime_error("window joint numerical admission");
            bytes += z.bytes;
            cap = nextcap;
            window.push_back(std::move(z));
        }
    global_window_run(pool, window, byz, sides, weights, bytes);
}
static void global_windows_output(std::ostream &out) {
    out << ",\"global_window_limit\":" << global_window_limit
        << ",\"global_retire_seconds\":" << global_retire_seconds
        << ",\"global_metadata_free_seconds\":" << global_metadata_free_seconds
        << ",\"global_table_release_seconds\":" << global_table_release_seconds << ",\"global_windows\":[";
    for (size_t i = 0; i < global_window_reports.size(); i++) {
        if (i)
            out << ',';
        out << global_window_reports[i];
    }
    out << ']';
}
