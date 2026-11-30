// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Exact unit-lower congruence closing.
// Instrumentation extended to packed immutable arrays.
// Consume a square left operand, replacing each completed row panel.
// The entire right operand is converted before any left entry is overwritten.
// This is exact only under the same nonnegative Binary64 dot bound as dense().
static bool lean_end =
    std::getenv("AT_JACKSON_LEAN_END") ? std::stoi(std::getenv("AT_JACKSON_LEAN_END")) != 0 : true;
static int end_panel =
    std::getenv("AT_JACKSON_END_PANEL") ? std::stoi(std::getenv("AT_JACKSON_END_PANEL")) : 256;
static std::atomic<W> end_panel_calls{0}, end_fallback_calls{0}, end_double_peak{0}, end_released_entries{0};
static Matrix multiply_left_inplace(Matrix left, const Matrix &right) {
    if (left.c != right.r || right.r != right.c)
        throw std::runtime_error("in-place end product shape");
    int m = left.r, n = right.c, k = left.c;
#ifdef ATROWS_BLAS
    if (W(k) <= ((W(1) << 53) - 1) / (W(P - 1) * (P - 1)) && W(m) * n * k >= dense_threshold) {
        int panel = std::min(end_panel, m);
        W entries = W(k) * n + W(panel) * (k + n);
        if (entries > entry_limit)
            throw std::runtime_error("in-place end workspace budget");
        W old = end_double_peak.load();
        while (old < entries && !end_double_peak.compare_exchange_weak(old, entries)) {
        }
        std::vector<double> b(right.v.begin(), right.v.end()), a(W(panel) * k), c(W(panel) * n);
        for (int start = 0; start < m; start += panel) {
            check();
            int count = std::min(panel, m - start);
            for (W i = 0; i < W(count) * k; i++)
                a[i] = left.v[W(start) * k + i];
            cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, count, n, k, 1, a.data(), k, b.data(), n,
                        0, c.data(), n);
            check();
            for (W i = 0; i < W(count) * n; i++) {
                W integer = c[i];
                if (double(integer) != c[i])
                    throw std::runtime_error("in-place end noninteger");
                left.v[W(start) * n + i] = integer % P;
            }
            end_panel_calls++;
            blas_calls++;
            blas_terms += W(count) * n * k;
        }
        return left;
    }
#endif
    end_fallback_calls++;
    return multiply(left, right);
}
static void release_end_vector(std::vector<U> &value) {
    end_released_entries += value.size();
    std::vector<U>().swap(value);
}
// Barrier-only inventory of owned numerical vector capacities. Containers,
// thread-local GT state, BLAS internals and allocator overhead are not counted.
static std::vector<std::string> memory_snapshots;
static void numerical_snapshot(const std::string &label) {
    std::map<std::string, W> bytes;
    for (const auto &n : nodes) {
        bytes["bases"] += sizeof(U) * n.X.capacity();
        bytes["norms"] += sizeof(U) * (n.norms.capacity() + n.inorms.capacity() + n.ambient_norms.capacity());
    }
    for (const auto &r : rows)
        for (const auto &b : r.blocks)
            bytes["local_rows"] += sizeof(U) * b.A.capacity();
    for (const auto &w : whole_jobs) {
        bytes["whole_values"] += sizeof(U) * w.value.v.capacity();
        bytes["whole_factors"] += sizeof(U) * (w.form.rows.v.capacity() + w.form.diagonal.capacity());
    }
    for (const auto &c : compose_jobs) {
        bytes["composed_values"] += sizeof(U) * c.value.v.capacity();
        bytes["shared_factors"] += sizeof(U) * c.shared.v.capacity();
    }
    for (const auto &item : pairings)
        bytes["pairings"] += sizeof(U) * item.second.v.capacity();
    for (const auto &item : lower_hodge)
        bytes["lower_hodge"] += sizeof(U) * item.second.v.capacity();
    for (const auto &item : hodge_shared)
        bytes["hodge_shared"] += sizeof(U) * item.second.v.capacity();
    for (const auto &item : selections)
        bytes["selector_matrices"] += sizeof(U) * item.second.E.v.capacity();
    bytes["packed_bases"] = packed_basis_bytes;
    bytes["packed_shared"] = packed_shared_bytes;
    bytes["packed_hodge"] = packed_hodge_bytes;
    bytes["early_picks"] = compact_pick_bytes;
    bytes["compact_columns"] = compact_column_bytes;
    W total = 0;
    std::ostringstream out;
    out << "{\"barrier\":\"" << label << "\",\"arrays\":{";
    bool comma = false;
    for (const auto &item : bytes) {
        if (comma)
            out << ',';
        comma = true;
        out << '"' << item.first << "\":" << item.second;
        total += item.second;
    }
    out << "},\"numerical_capacity_bytes\":" << total << ",\"peak_rss_so_far\":" << rss_peak() << '}';
    memory_snapshots.push_back(out.str());
}
static W retired_pairing_entries = 0;
static void retire_hodge_inputs() {
    for (const auto &item : pairings)
        retired_pairing_entries += item.second.v.size();
    for (const auto &item : lower_hodge)
        retired_pairing_entries += item.second.v.size();
    pairings.clear();
    lower_hodge.clear();
}
#include "work_queue.hpp"
// A model for named matrix workspaces, not a whole-RSS certificate. The
// persistent phase data, GT caches, containers and BLAS-private storage are extra.
static W end_workspace_limit =
    std::getenv("AT_JACKSON_END_WORKSPACE") ? std::stoull(std::getenv("AT_JACKSON_END_WORKSPACE")) : 0;
static W end_reserved_peak = 0, end_largest_weight = 0;
static W end_matrix_weight(const EndType &t) {
    W q = nodes[t.left].q, D = nodes[t.left].D, r = 0;
    for (int id : {t.left, t.dl})
        for (auto b : nodes[id].branches) {
            for (int child : nodes[b.id].child_ids)
                r = std::max<W>(r, nodes[child].q);
            int rid = row_ids.at({b.id, (1 << (nodes[b.id].d)) - 1});
            for (const auto &block : rows[rid].blocks)
                r = std::max<W>(r, nodes[block.target].q);
        }
    W panel = std::max({32, 128, principal_panel_size, end_panel, tiled_gram_panel});
    // Deliberately sum rather than maximize the separate panel bounds. Include
    // small-product fallbacks and linear coordinate buffers. Assumptions below.
    // Conservative extra numerical workspace for the symmetric closing and its optional full reconstruction.
    return ((sparse_gram_mode == 4 ? 16 : 28) + (congruence_enabled ? 20 : 0) +
            (verify_congruence ? 32 : 0)) *
               q * q +
           32 * r * q + 64 * panel * q + 512 * panel * panel + 64 * D + 8388608;
}
static void selected_jobs(const std::vector<int> &jobs, const std::vector<EndType> &types, int workers,
                          const std::function<void(int)> &body) {
    if (!end_workspace_limit) {
        tower_jobs(jobs, workers, body);
        return;
    }
    if (!lean_end || dump_forms || verify_principal_panels || verify_sparse_gram || verify_square_forms ||
        square_forms || triangular_forms || (sparse_gram_mode != 0 && sparse_gram_mode != 4) || P > 65535 ||
        new_gate_mode != 3)
        throw std::runtime_error("end matrix workspace model configuration");
    std::vector<uint64_t> weights(types.size());
    for (int id : jobs) {
        weights[id] = end_matrix_weight(types[id]);
        end_largest_weight = std::max<W>(end_largest_weight, weights[id]);
    }
    auto result = at_weighted_jobs(jobs, weights, workers, end_workspace_limit, [&](int id) {
        reset_work();
        try {
            check();
            body(id);
        } catch (...) {
            reset_work();
            throw;
        }
        reset_work();
    });
    end_reserved_peak = result.peak_reserved;
}
