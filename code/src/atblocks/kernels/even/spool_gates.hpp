// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Exact receiver coefficients held only while splitting one lower-type table.
static bool factor_spool_hold_inputs = false;
static int spool_gate_zid = -1;
static W spool_gate_bytes = 0, spool_gate_peak = 0;
static std::vector<std::vector<uint16_t>> spool_gate_values;
static std::atomic<W> spool_gate_builds{0}, spool_gate_hits{0};
static double spool_gate_seconds = 0;
static W spool_gate_weight(const GlobalWindowZ &z, const std::vector<GlobalSide> &sides) {
    W bytes = 0;
    for (const auto &req : z.requests) {
        W q = sides[req.sid].locs.size();
        bytes += 2 * q * q;
    }
    return bytes;
}
static void spool_gate_prepare(ATGlobalPool &pool, const GlobalWindowZ &z,
                               const std::vector<std::vector<std::pair<int, int>>> &byz,
                               const std::vector<GlobalSide> &sides) {
    if (spool_gate_zid >= 0 || !spool_gate_values.empty() || !receiver_enabled)
        throw std::runtime_error("spool gate lifecycle");
    double start = elapsed();
    spool_gate_bytes = spool_gate_weight(z, sides);
    if (spool_gate_bytes >= resident_window_free() ||
        z.max_receiver_work > resident_window_free() - spool_gate_bytes)
        throw std::runtime_error("spool gate reservation");
    resident_other_bytes += spool_gate_bytes;
    spool_gate_peak = std::max(spool_gate_peak, spool_gate_bytes);
    spool_gate_values.resize(sides.size());
    std::vector<int> jobs(z.requests.size());
    std::iota(jobs.begin(), jobs.end(), 0);
    std::vector<uint64_t> weights;
    for (const auto &req : z.requests)
        weights.push_back(req.workspace);
    auto result = pool.run(jobs, weights, resident_window_free(), [&](int i) {
        reset_work();
        end_gate_stats = {};
        gram_gate_stats = {};
        const auto &req = z.requests[i];
        const auto &s = sides[req.sid];
        std::vector<int> group;
        for (size_t k = req.begin; k < req.end; k++)
            group.push_back(byz[z.cache.zid][k].second);
        Matrix C = receiver_gram_gate(nodes[s.node], s.locs, group, z.cache.zid);
        symmetric_check(C);
        auto &saved = spool_gate_values[req.sid];
        saved.resize(C.v.size());
        if (saved.capacity() != C.v.size())
            throw std::runtime_error("spool gate packed capacity");
        for (W k = 0; k < C.v.size(); k++) {
            if (C.v[k] >= P)
                throw std::runtime_error("spool gate residue");
            saved[k] = uint16_t(C.v[k]);
        }
        spool_gate_builds++;
        collect_end_gate_stats();
        collect_gram_gate_stats();
        reset_work();
    });
    resident_window_peak(0, result.peak_reserved);
    spool_gate_zid = z.cache.zid;
    spool_gate_seconds += elapsed() - start;
}
static Matrix spool_gate_read(int sid, int zid, int q) {
    if (zid != spool_gate_zid || spool_gate_values.at(sid).size() != W(q) * q)
        throw std::runtime_error("spool gate read shape");
    Matrix C(q, q);
    const auto &values = spool_gate_values[sid];
    for (W k = 0; k < values.size(); k++)
        C.v[k] = values[k];
    spool_gate_hits++;
    return C;
}
static void spool_gate_clear() {
    if (spool_gate_zid < 0 || resident_other_bytes < spool_gate_bytes)
        throw std::runtime_error("spool gate clear lifecycle");
    std::vector<std::vector<uint16_t>>().swap(spool_gate_values);
    resident_other_bytes -= spool_gate_bytes;
    spool_gate_bytes = 0;
    spool_gate_zid = -1;
}
