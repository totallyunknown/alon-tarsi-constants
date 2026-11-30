// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// A lower type occurs in exactly one global window. Once all its receivers
// have accumulated the product table, its packed local factors are dead.
static bool window_consume_active = false;
static std::vector<std::vector<int>> window_shared_ids;
static std::vector<std::vector<std::pair<int, int>>> window_hodge_keys;
static W window_consumed_bytes = 0, window_consumed_targets = 0, window_consumed_factors = 0;
static void window_consume_begin() {
    window_consume_active = !verify_coarse_cache;
    consumed_end_targets.assign(nodes.size(), 0);
    if (!window_consume_active)
        return;
    if (!packed_reads_ready)
        throw std::runtime_error("window consume requires packed inputs");
    window_shared_ids.resize(nodes.size());
    window_hodge_keys.resize(nodes.size());
    for (int i = 0; i < int(compose_jobs.size()); i++)
        if (!packed_shared[i].empty() || factor_spool_has_shared(i))
            window_shared_ids[compose_jobs[i].target].push_back(i);
    for (const auto &x : packed_hodge)
        if (!x.second.empty() || factor_spool_has_hodge(x.first))
            window_hodge_keys[x.first.second].push_back(x.first);
}
static void window_consume_finish(const std::vector<GlobalWindowZ> &window) {
    if (!window_consume_active)
        return;
    for (const auto &z : window) {
        int id = z.cache.zid;
        if (consumed_end_targets.at(id))
            throw std::runtime_error("lower type consumed twice");
        for (int i : window_shared_ids[id]) {
            auto &v = packed_shared[i];
            W bytes = 2 * v.capacity();
            window_consumed_bytes += bytes;
            packed_shared_bytes -= bytes;
            std::vector<uint16_t>().swap(v);
            window_consumed_factors++;
        }
        for (auto key : window_hodge_keys[id]) {
            auto &v = packed_hodge.at(key);
            W bytes = 2 * v.capacity();
            window_consumed_bytes += bytes;
            packed_hodge_bytes -= bytes;
            std::vector<uint16_t>().swap(v);
            window_consumed_factors++;
        }
        consumed_end_targets[id] = 1;
        window_consumed_targets++;
    }
}
static void window_consume_output(std::ostream &out) {
    out << ",\"window_consume_active\":" << (window_consume_active ? "true" : "false")
        << ",\"window_consumed_bytes\":" << window_consumed_bytes
        << ",\"window_consumed_targets\":" << window_consumed_targets
        << ",\"window_consumed_factors\":" << window_consumed_factors;
}
