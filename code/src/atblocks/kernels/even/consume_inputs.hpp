// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Last-use retirement in compact preparation. Matrix shapes and all end-form
// factors/diagonals survive; only arrays with no remaining reader are freed.
static bool consume_inputs_active = false;
static std::unique_ptr<std::atomic<int>[]> consume_basis_users, consume_whole_users, consume_row_users;
static std::atomic<W> consume_basis_bytes{0}, consume_whole_bytes{0}, consume_row_bytes{0},
    consume_value_bytes{0}, consume_pairing_bytes{0};
static std::atomic<W> consume_basis_last{0}, consume_whole_last{0}, consume_row_last{0};
static void consume_array(std::vector<U> &v, std::atomic<W> &counter) {
    counter += sizeof(U) * v.capacity();
    std::vector<U>().swap(v);
}
static std::vector<int> consume_lower_rows(const CompactRequest &req) {
    const Row &r = rows[req.row];
    const Node &s = nodes[r.source];
    std::vector<int> result;
    if (s.d < 2)
        return result;
    for (auto b : s.branches) {
        auto it = row_ids.find({b.id, r.mask & ((1 << (s.d - 1)) - 1)});
        if (it != row_ids.end())
            result.push_back(it->second);
    }
    return result;
}
static void consume_inputs_begin(int n) {
    consume_inputs_active = !target_minor_reference;
    if (!consume_inputs_active)
        return;
    if (!global_enabled || !compact_saved_available || !packed_reads_requested || align_lower)
        throw std::runtime_error("compact consume configuration");
    consume_basis_users.reset(new std::atomic<int>[nodes.size()] {});
    consume_whole_users.reset(new std::atomic<int>[nodes.size()] {});
    consume_row_users.reset(new std::atomic<int>[rows.size()] {});
    std::set<std::tuple<int, int, int>> needed_pairs;
    for (const auto &req : compact_requests) {
        int src = rows[req.row].source;
        consume_basis_users[src]++;
        for (int t : rows[req.row].targets)
            consume_whole_users[t]++;
        for (int r : consume_lower_rows(req))
            consume_row_users[r]++;
        if (req.original >= 0 && !needed_pairs.emplace(req.original, src, n).second)
            throw std::runtime_error("duplicate compact pairing consumer");
    }
    // All whole operators have already been constructed at this barrier.
    for (size_t i = 0; i < nodes.size(); i++)
        if (!consume_basis_users[i])
            consume_array(nodes[i].X, consume_basis_bytes);
    for (auto &w : whole_jobs) {
        consume_array(w.value.v, consume_value_bytes);
        if (!consume_whole_users[w.node])
            consume_array(w.form.rows.v, consume_whole_bytes);
    }
    for (auto &c : compose_jobs)
        consume_array(c.value.v, consume_value_bytes);
    for (size_t i = 0; i < rows.size(); i++)
        if (!consume_row_users[i])
            for (auto &b : rows[i].blocks)
                consume_array(b.A, consume_row_bytes);
    for (auto &p : pairings)
        if (!needed_pairs.count(p.first))
            consume_array(p.second.v, consume_pairing_bytes);
    consume_input_phase = true;
}
static void consume_input_ready(const CompactRequest &req, int n) {
    if (!consume_inputs_active)
        return;
    int src = rows[req.row].source;
    if (req.original >= 0)
        consume_array(pairings.at({req.original, src, n}).v, consume_pairing_bytes);
    int before = consume_basis_users[src].fetch_sub(1);
    if (before <= 0)
        throw std::runtime_error("compact source consumer underflow");
    if (before == 1) {
        consume_array(nodes[src].X, consume_basis_bytes);
        consume_basis_last++;
    }
}
static void consume_action_ready(const CompactRequest &req) {
    if (!consume_inputs_active)
        return;
    for (int r : consume_lower_rows(req)) {
        int before = consume_row_users[r].fetch_sub(1);
        if (before <= 0)
            throw std::runtime_error("compact row consumer underflow");
        if (before == 1) {
            for (auto &b : rows[r].blocks)
                consume_array(b.A, consume_row_bytes);
            consume_row_last++;
        }
    }
}
static void consume_factor_ready(int target) {
    if (!consume_inputs_active)
        return;
    int before = consume_whole_users[target].fetch_sub(1);
    if (before <= 0)
        throw std::runtime_error("compact whole consumer underflow");
    if (before == 1) {
        consume_array(whole_jobs.at(whole_ids.at({target, false})).form.rows.v, consume_whole_bytes);
        consume_whole_last++;
    }
}
static void consume_inputs_finish() {
    if (!consume_inputs_active)
        return;
    for (size_t i = 0; i < nodes.size(); i++)
        if (consume_basis_users[i] || consume_whole_users[i] || nodes[i].X.capacity())
            throw std::runtime_error("compact inputs not fully consumed");
    for (size_t i = 0; i < rows.size(); i++) {
        if (consume_row_users[i])
            throw std::runtime_error("compact rows not fully consumed");
        for (const auto &b : rows[i].blocks)
            if (b.A.capacity())
                throw std::runtime_error("compact row buffer remains");
    }
    for (const auto &w : whole_jobs)
        if (w.form.rows.v.capacity() || w.value.v.capacity())
            throw std::runtime_error("compact whole buffer remains");
    for (const auto &p : pairings)
        if (p.second.v.capacity())
            throw std::runtime_error("compact pairing buffer remains");
}
static void consume_inputs_output(std::ostream &out) {
    out << ",\"consume_inputs_active\":" << (consume_inputs_active ? "true" : "false")
        << ",\"consume_basis_bytes\":" << consume_basis_bytes
        << ",\"consume_whole_bytes\":" << consume_whole_bytes
        << ",\"consume_row_bytes\":" << consume_row_bytes
        << ",\"consume_value_bytes\":" << consume_value_bytes
        << ",\"consume_pairing_bytes\":" << consume_pairing_bytes
        << ",\"consume_basis_last\":" << consume_basis_last
        << ",\"consume_whole_last\":" << consume_whole_last << ",\"consume_row_last\":" << consume_row_last;
}
