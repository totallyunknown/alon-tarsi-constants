// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Load several lower types per admitted window. Oversized tables are split
// into disjoint parent pairs, retaining factors and receiver coefficients.
static W spool_windows = 0, spool_max_window_types = 0, spool_split_types = 0, spool_split_parts = 0;
static void spool_assert_retired(const std::vector<int> &zids) {
    for (int zid : zids)
        for (const auto &r : factor_spool_records.at(zid))
            if (!factor_spool_vector(r).empty())
                throw std::runtime_error("factor spool input survived window");
}
static void spool_load_checked(const GlobalWindowZ &z) {
    factor_spool_load(z.cache.zid);
    for (int token : z.cache.tokens) {
        auto v = coarse_view(token, z.cache.zid);
        if (v.r && v.r != z.rank)
            throw std::runtime_error("factor spool loaded rank");
    }
    factor_spool_peak_input =
        std::max<W>(factor_spool_peak_input, packed_shared_bytes.load() + packed_hodge_bytes.load());
}
static GlobalWindowZ spool_empty_part(const GlobalWindowZ &z) {
    GlobalWindowZ p;
    p.rank = z.rank;
    p.requests = z.requests;
    p.max_product_work = z.max_product_work;
    p.max_receiver_work = z.max_receiver_work;
    p.cache.zid = z.cache.zid;
    p.cache.tokens = z.cache.tokens;
    p.cache.dims = z.cache.dims;
    p.cache.index = z.cache.index;
    p.cache.right.resize(z.cache.right.size());
    p.bytes = 8 * W(p.cache.tokens.size()) * p.cache.tokens.size();
    return p;
}
static void spool_split_table(ATGlobalPool &pool, GlobalWindowZ &z,
                              const std::vector<std::vector<std::pair<int, int>>> &byz,
                              std::vector<GlobalSide> &sides, const std::vector<uint64_t> &weights,
                              W maxwork) {
    if (!receiver_enabled)
        throw std::runtime_error("spool splitting requires receiver bounds");
    W input = factor_spool_input_bytes(z.cache.zid), gates = spool_gate_weight(z, sides),
      free = resident_window_free();
    W work = std::max(z.max_receiver_work, z.max_product_work),
      index = 8 * W(z.cache.tokens.size()) * z.cache.tokens.size();
    if (input > free || gates > free - input || work > free - input - gates ||
        index >= free - input - gates - work)
        throw std::runtime_error("spool split base admission");
    W cap = std::min(global_table_limit, free - input - gates - work);
    if (index >= cap)
        throw std::runtime_error("spool split index admission");
    // Every individual pair must fit before any numeric table is allocated.
    for (int a = 0; a < int(z.cache.right.size()); a++)
        for (int b : z.cache.right[a])
            if (2 * W(z.cache.dims[a]) * z.cache.dims[b] > cap - index)
                throw std::runtime_error("spool split single pair admission");
    spool_load_checked(z);
    spool_gate_prepare(pool, z, byz, sides);
    spool_split_types++;
    GlobalWindowZ part = spool_empty_part(z);
    W emitted = 0, pairs = 0, entries = 0;
    auto flush = [&](bool last) {
        if (!part.pairs)
            throw std::runtime_error("empty spool split part");
        W table = part.bytes;
        pairs += part.pairs;
        entries += part.cache.entries;
        std::vector<GlobalWindowZ> one;
        one.push_back(std::move(part));
        factor_spool_hold_inputs = !last;
        global_window_run(pool, one, byz, sides, weights, table);
        factor_spool_hold_inputs = false;
        emitted++;
        spool_split_parts++;
        spool_windows++;
        spool_max_window_types = std::max<W>(spool_max_window_types, 1);
        if (!last)
            part = spool_empty_part(z);
    };
    for (int a = 0; a < int(z.cache.right.size()); a++)
        for (int b : z.cache.right[a]) {
            W values = W(z.cache.dims[a]) * z.cache.dims[b], bytes = 2 * values;
            if (part.pairs && bytes > cap - part.bytes)
                flush(false);
            if (bytes > cap - part.bytes)
                throw std::runtime_error("spool split pair overflow");
            part.cache.right[a].push_back(b);
            part.cache.entries += values;
            part.bytes += bytes;
            part.pairs++;
        }
    flush(true);
    if (pairs != z.pairs || entries != z.cache.entries)
        throw std::runtime_error("spool split exact pair coverage");
    // The legacy counter counts logical lower types; window reports show parts.
    global_z_count -= emitted - 1;
    spool_gate_clear();
    spool_assert_retired({z.cache.zid});
}
static void factor_spool_windows(ATGlobalPool &pool, const std::vector<std::vector<std::pair<int, int>>> &byz,
                                 std::vector<GlobalSide> &sides, const std::vector<uint64_t> &weights,
                                 W maxwork) {
    W input = 0, table = 0, work = 0;
    std::vector<GlobalWindowZ> pending;
    auto fits = [&](W i, W t, W w) {
        W free = resident_window_free();
        return t <= global_table_limit && i <= free && w <= free - i && t <= free - i - w;
    };
    auto flush = [&]() {
        if (pending.empty())
            return;
        if (!fits(input, table, work))
            throw std::runtime_error("spool joint window admission");
        std::vector<int> ids;
        for (const auto &z : pending) {
            spool_load_checked(z);
            ids.push_back(z.cache.zid);
        }
        spool_windows++;
        spool_max_window_types = std::max<W>(spool_max_window_types, pending.size());
        global_window_run(pool, pending, byz, sides, weights, table);
        spool_assert_retired(ids);
        input = table = work = 0;
    };
    for (int zid = 0; zid < int(byz.size()); zid++)
        if (!byz[zid].empty()) {
            check();
            double start = elapsed();
            auto z = global_plan_z(zid, byz[zid], sides);
            global_planning_seconds += elapsed() - start;
            if (!z.cache.entries)
                continue;
            W zi = factor_spool_input_bytes(zid),
              zw = std::max(receiver_enabled ? z.max_receiver_work : maxwork, z.max_product_work);
            if (!pending.empty() && (!fits(input + zi, table + z.bytes, std::max(work, zw)) ||
                                     (global_window_limit && pending.size() >= size_t(global_window_limit))))
                flush();
            if (!fits(zi, z.bytes, zw)) {
                spool_split_table(pool, z, byz, sides, weights, maxwork);
                continue;
            }
            input += zi;
            table += z.bytes;
            work = std::max(work, zw);
            pending.push_back(std::move(z));
        }
    flush();
}
static void spool_windows_output(std::ostream &out) {
    out << ",\"spool_windows\":" << spool_windows << ",\"spool_max_window_types\":" << spool_max_window_types
        << ",\"spool_split_types\":" << spool_split_types << ",\"spool_split_parts\":" << spool_split_parts
        << ",\"spool_gate_builds\":" << spool_gate_builds << ",\"spool_gate_hits\":" << spool_gate_hits
        << ",\"spool_gate_peak_bytes\":" << spool_gate_peak
        << ",\"spool_gate_seconds\":" << spool_gate_seconds;
}
