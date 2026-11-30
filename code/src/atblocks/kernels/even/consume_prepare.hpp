// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Build top local actions and their shared factors without full top rows.
// The existing lower whole operators, global-z contraction and exact closing
// are retained. This prototype requires the canonical (unaligned) bases.
struct CompactRequest {
    int row, original, token;
};
static std::vector<CompactRequest> compact_requests;
static std::atomic<W> early_action_terms{0}, early_canonical_full_terms{0}, early_solve_terms{0};
static std::atomic<W> compact_input_terms{0}, compact_factor_terms{0}, compact_local_entries{0},
    compact_factor_entries{0};
static W compact_full_local_entries = 0, compact_full_factor_entries = 0, compact_rows_omitted = 0;
static W compact_prepare_work_peak = 0, compact_selection_work_peak = 0, compact_reference_entries = 0;
static double compact_prepare_seconds = 0, compact_early_selection_seconds = 0;
#include "consume_inputs.hpp"
#include "consume_action.hpp"

static void compact_prepare_selection(const std::vector<int> &jobs, const std::vector<EndType> &types,
                                      int threads, int n) {
    if (align_lower || !global_enabled || compact_ready || !phase_work_enabled)
        throw std::runtime_error("compact canonical/global selection configuration");
    receiver_config();
    phase_work_config();
    double begin = elapsed();
    compact_saved_picks.resize(types.size());
    compact_saved_seconds.resize(types.size());
    std::vector<uint64_t> weights(types.size());
    W bound = 0;
    for (int i : jobs) {
        W q = nodes[types[i].left].q;
        bound += q * q + 7 * q;
        weights[i] = phase_selection_weight(types[i]);
    }
    if (bound >= global_budget)
        throw std::runtime_error("compact early picks admission");
    ATGlobalPool pool(threads);
    auto chosen = pool.run(jobs, weights, global_budget - bound, [&](int i) {
        reset_work();
        double start = elapsed();
        auto pick = select_principal(types[i].left, false);
        W q = nodes[types[i].left].q;
        if (pick.gram.v.capacity() || pick.triangle.v.capacity() != q * q || pick.selected.capacity() != q ||
            pick.diagonal.capacity() != q || pick.inverse.capacity() != q)
            throw std::runtime_error("compact LDL-only capacities");
        phase_selection_checks++;
        phase_gram_entries_avoided += q * q;
        compact_saved_picks[i] = GlobalPick::pack(std::move(pick));
        compact_saved_seconds[i] = elapsed() - start;
        reset_work();
    });
    if (chosen.completed != jobs.size())
        throw std::runtime_error("compact early selection count");
    compact_selection_work_peak = bound + chosen.peak_reserved;
    for (int i : jobs)
        compact_pick_bytes += compact_saved_picks[i].bytes();
    if (compact_pick_bytes != bound)
        throw std::runtime_error("compact retained picks");
    std::map<int, std::set<int>> wanted;
    std::map<int, std::pair<int, int>> identity;
    for (int i : jobs) {
        const auto &t = types[i];
        for (int side = 0; side < 2; side++) {
            auto locs = selected_locations(side ? t.dl : t.left, compact_saved_picks[i].meta.selected,
                                           side ? t.left : -1);
            for (const auto &loc : locs) {
                int token = compact_token(loc.rid, loc.original);
                auto key = std::make_pair(loc.rid, loc.original);
                auto found = identity.emplace(token, key);
                if (!found.second && found.first->second != key)
                    throw std::runtime_error("compact token collision");
                for (auto x : loc.selected)
                    wanted[token].insert(x.second);
            }
        }
    }
    for (const auto &kv : wanted) {
        int token = kv.first;
        auto key = identity.at(token);
        const Node &src = nodes[rows[key.first].source];
        auto &columns = compact_columns[token];
        columns.assign(kv.second.begin(), kv.second.end());
        auto &positions = compact_positions[token];
        positions.assign(src.q, -1);
        for (int j = 0; j < int(columns.size()); j++) {
            int col = columns[j];
            if (col < 0 || col >= src.q)
                throw std::runtime_error("compact source coordinate");
            positions[col] = j;
        }
        compact_column_bytes += sizeof(int) * (columns.capacity() + positions.capacity());
        compact_requests.push_back({key.first, key.second, token});
    }
    // The exact local requests determine all Hodge matrices that will be read.
    if (lazy_basis_active) {
        for (const auto &req : compact_requests) {
            int src = rows[req.row].source;
            lazy_basis_ensure(src);
            if (req.original >= 0) {
                lazy_basis_ensure(req.original);
                prepared_pairing(req.original, src, n);
            }
        }
        for (const auto &t : types) {
            auto lb = nodes[t.left].branches.front();
            auto rb =
                nodes[t.dl].branches.at(nodes[t.dl].where.at(complement(nodes[lb.id].nu, nodes[lb.id].d, n)));
            lazy_basis_ensure(lb.id);
            lazy_basis_ensure(rb.id);
            upper_scale[t.left] = similitude_ambient(t.left, t.dl, n);
        }
    } else {
        // Prepare all pairings serially before any parallel local action. This
        // also covers full-upper reference controls, which use every child pair.
        for (const auto &t : types) {
            for (auto br : nodes[t.left].branches) {
                int other = node_id(complement(nodes[br.id].nu, nodes[br.id].d, n), nodes[br.id].content);
                prepared_pairing(br.id, other, n);
                prepared_pairing(other, br.id, n);
            }
            upper_scale[t.left] = similitude_ambient(t.left, t.dl, n);
        }
    }
    pairings_frozen = true;
    compact_saved_available = true;
    compact_early_selection_seconds = elapsed() - begin;
}

static void compact_lower_rows(int n, int threads) {
    phase = 2;
    ATGlobalPool pool(threads);
    std::mutex totals;
    for (int depth = 1; depth < n / 2 - 1; depth++) {
        std::vector<int> jobs;
        std::vector<uint64_t> weights(rows.size());
        for (int r = 0; r < int(rows.size()); r++)
            if (nodes[rows[r].source].d == depth && demand_closure_row_needed(r)) {
                jobs.push_back(r);
                weights[r] = row_payload(r);
            }
        std::sort(jobs.begin(), jobs.end(), [&](int a, int b) { return weights[a] > weights[b]; });
        auto result = pool.run(jobs, weights, workspace_limit, [&](int r) {
            reset_work();
            check();
            pc_local(r);
            row_done++;
            std::lock_guard<std::mutex> lock(totals);
            auto &s = phase_stats;
            s.basis += basis_entries;
            s.local += local_entries;
            s.fe += fe_edges;
            s.swaps += swap_entries;
            s.gates += gate_entries;
            s.requests += gate_requests;
            s.hits += gate_cache_hits;
            s.blas += blas_calls;
            s.terms += blas_terms;
            s.peak_fe = std::max(s.peak_fe, fe_edges);
            s.peak_swaps = std::max(s.peak_swaps, swap_entries);
            s.peak_gates = std::max(s.peak_gates, gate_live_peak);
            s.peak_z = std::max(s.peak_z, peak_intermediate);
            reset_work();
        });
        reservation_peak = std::max<W>(reservation_peak, result.peak_reserved);
    }
}
static W compact_action_weight(const CompactRequest &request) {
    const Row &r = rows[request.row];
    const Node &src = nodes[r.source];
    W k = compact_columns.at(request.token).size(), outputs = 0, peak = 0;
    for (int t : r.targets) {
        const Node &out = nodes[t];
        outputs += W(out.q) * k;
        peak = std::max<W>(peak, dense_payload(out.q, k, out.q) + 8 * W(out.q) * out.q + 8 * W(out.q) * k);
    }
    for (auto br : src.branches) {
        auto it = row_ids.find({br.id, r.mask & ((1 << (src.d - 1)) - 1)});
        if (it == row_ids.end())
            continue;
        for (const auto &b : rows[it->second].blocks)
            peak = std::max<W>(peak, dense_payload(nodes[b.target].q, k, nodes[br.id].q));
    }
    if (request.original >= 0)
        peak = std::max<W>(peak, dense_payload(src.D, k, src.q));
    // All local outputs, input vectors, triangular/FP64 temporaries and one
    // shared-factor product coexist. Persistent bases/factors are additional.
    return 8 * outputs + 8 * W(src.D) * k + 8 * W(src.q) * k + peak + 8388608;
}
static void compact_build_factors(int n, int threads) {
    double begin = elapsed();
    std::set<int> requested_rows;
    for (const auto &req : compact_requests)
        requested_rows.insert(req.row);
    for (int rid = 0; rid < int(rows.size()); rid++)
        if (nodes[rows[rid].source].d == n / 2 - 1) {
            auto &row = rows[rid];
            if (!row.blocks.empty())
                throw std::runtime_error("full top row built before compact action");
            compact_rows_omitted++;
            for (int t : row.targets) {
                row.blocks.push_back({t, {}});
                compact_full_local_entries += W(nodes[row.source].q) * nodes[t].q;
            }
            row_done++;
        }
    // Precreate map values and matrix metadata; workers never mutate maps.
    for (const auto &req : compact_requests) {
        int k = compact_columns.at(req.token).size();
        for (int t : rows[req.row].targets) {
            const auto &F = whole_jobs.at(whole_ids.at({t, false})).form;
            if (req.original >= 0) {
                Matrix shape;
                shape.r = F.rows.r;
                shape.c = k;
                if (!hodge_shared.emplace(std::make_pair(req.original, t), std::move(shape)).second)
                    throw std::runtime_error("duplicate compact Hodge factor");
            }
        }
    }
    for (auto &c : compose_jobs)
        if (nodes[c.target].d == n / 2 - 1) {
            c.shared_ready = true;
            compact_full_factor_entries +=
                W(whole_jobs.at(whole_ids.at({c.target, false})).form.rows.r) * nodes[rows[c.row].source].q;
        }
    std::vector<int> jobs(compact_requests.size());
    std::iota(jobs.begin(), jobs.end(), 0);
    std::vector<uint64_t> weights(jobs.size());
    for (int i : jobs)
        weights[i] = compact_action_weight(compact_requests[i]);
    std::sort(jobs.begin(), jobs.end(), [&](int a, int b) { return weights[a] > weights[b]; });
    consume_inputs_begin(n);
    ATGlobalPool pool(threads);
    auto result = pool.run(jobs, weights, workspace_limit, [&](int i) {
        reset_work();
        const auto &req = compact_requests[i];
        const Row &r = rows[req.row];
        const Node &src = nodes[r.source];
        const auto &columns = compact_columns.at(req.token);
        int k = columns.size();
        Matrix input(src.D, k);
        if (src.X.size() != W(src.D) * src.q)
            throw std::runtime_error("compact source basis read after retirement");
        if (req.original < 0) {
            for (int a = 0; a < src.D; a++)
                for (int j = 0; j < k; j++)
                    input.v[W(a) * k + j] = src.X[W(a) * src.q + columns[j]];
        } else {
            const Matrix &J = prepared_pairing(req.original, r.source, n);
            Matrix T(src.q, k);
            for (int a = 0; a < src.q; a++)
                for (int j = 0; j < k; j++)
                    T.v[W(a) * k + j] = mul(J.v[W(columns[j]) * J.c + a], src.inorms[a]);
            input.v = dense(src.X.data(), T.v.data(), src.D, k, src.q);
            compact_input_terms += W(src.D) * k * src.q;
        }
        consume_input_ready(req, n);
        auto outputs = early_action_apply(req.row, input);
        std::vector<U>().swap(input.v);
        consume_action_ready(req);
        for (int t : r.targets) {
            const auto &F = whole_jobs.at(whole_ids.at({t, false})).form;
            Matrix B(F.rows.r, k);
            if (F.rows.v.size() != W(F.rows.r) * F.rows.c)
                throw std::runtime_error("compact whole read after retirement");
            auto local = outputs.find(t);
            if (local != outputs.end()) {
                compact_local_entries += local->second.v.size();
                if (B.r) {
                    B.v = dense(F.rows.v.data(), local->second.v.data(), B.r, k, F.rows.c);
                    compact_factor_terms += W(B.r) * k * F.rows.c;
                }
                std::vector<U>().swap(local->second.v);
            }
            consume_factor_ready(t);
            compact_factor_entries += B.v.size();
            demand_pack_factor(req.row, req.original, t, B);
            if (req.original < 0)
                compose_jobs.at(compose_ids.at({req.row, t, false})).shared = std::move(B);
            else
                hodge_shared.at({req.original, t}) = std::move(B);
        }
        reset_work();
    });
    compact_prepare_work_peak = result.peak_reserved;
    for (const auto &c : compose_jobs)
        if (nodes[c.target].d == n / 2 - 1)
            compose_done++;
    consume_inputs_finish();
    compact_ready = true;
    compact_prepare_seconds = elapsed() - begin;
}
static void compact_reference_rows(int n, int threads) {
    // Optional independent full-upper control. Never used for timing or target
    // production; explicitly materialize the omitted top rows only here.
    std::vector<int> jobs;
    for (int r = 0; r < int(rows.size()); r++)
        if (nodes[rows[r].source].d == n / 2 - 1) {
            rows[r].blocks.clear();
            jobs.push_back(r);
        }
    tower_jobs(jobs, threads, [](int r) { local(r); });
    for (const auto &req : compact_requests) {
        int k = compact_columns.at(req.token).size();
        const Node &src = nodes[rows[req.row].source];
        Matrix T(src.q, k);
        if (req.original < 0) {
            for (int j = 0; j < k; j++)
                T.v[W(compact_columns.at(req.token)[j]) * k + j] = 1;
        } else {
            const auto &J = prepared_pairing(req.original, rows[req.row].source, n);
            for (int a = 0; a < src.q; a++)
                for (int j = 0; j < k; j++)
                    T.v[W(a) * k + j] =
                        mul(J.v[W(compact_columns.at(req.token)[j]) * J.c + a], src.inorms[a]);
        }
        for (int t : rows[req.row].targets) {
            const auto &F = whole_jobs.at(whole_ids.at({t, false})).form;
            Matrix expected(F.rows.r, k);
            if (const Block *L = row_block(req.row, t))
                if (expected.r) {
                    Matrix full(F.rows.r, src.q);
                    full.v = dense(F.rows.v.data(), L->A.data(), full.r, full.c, F.rows.c);
                    expected = multiply(full, T);
                }
            const auto &actual = req.original < 0
                                     ? compose_jobs.at(compose_ids.at({req.row, t, false})).shared
                                     : hodge_shared.at({req.original, t});
            if (actual.r != expected.r || actual.c != expected.c || actual.v != expected.v)
                throw std::runtime_error("compact versus full shared factor");
            compact_reference_entries += expected.v.size();
        }
    }
}
static void compact_output(std::ostream &out) {
    out << ",\"compact_preparation\":true,\"compact_requests\":" << compact_requests.size()
        << ",\"compact_rows_omitted\":" << compact_rows_omitted
        << ",\"compact_full_local_entries\":" << compact_full_local_entries
        << ",\"compact_local_entries\":" << compact_local_entries
        << ",\"compact_full_factor_entries\":" << compact_full_factor_entries
        << ",\"compact_factor_entries\":" << compact_factor_entries
        << ",\"compact_action_terms\":" << early_action_terms
        << ",\"compact_input_terms\":" << compact_input_terms
        << ",\"compact_solve_terms\":" << early_solve_terms
        << ",\"compact_factor_terms\":" << compact_factor_terms
        << ",\"compact_column_bytes\":" << compact_column_bytes
        << ",\"compact_selection_seconds\":" << compact_early_selection_seconds
        << ",\"compact_prepare_seconds\":" << compact_prepare_seconds
        << ",\"compact_selection_work_peak\":" << compact_selection_work_peak
        << ",\"compact_prepare_work_peak\":" << compact_prepare_work_peak
        << ",\"compact_reference_entries\":" << compact_reference_entries;
}
