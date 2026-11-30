// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Contiguous exact modular distribution.
// Live choices only: no archived pivot plan or modular answers are inputs.
// The budget covers retained numerical selection arrays, table values/offsets,
// and explicit matrix-workspace reservations. Persistent tower data, containers,
// GT caches, BLAS-private memory and allocator overhead remain outside this model.
static bool live_batch_enabled = false;
static W live_batch_budget = 0, live_table_limit = 0, live_reserved_peak = 0, live_selection_peak = 0;
static int live_batch_max = 8;
static W live_selected_once = 0, live_finished_once = 0;
static std::vector<std::string> live_batch_reports;
static void live_batch_config() {
    live_batch_enabled = std::getenv("AT_JACKSON_LIVE_BATCH") != nullptr;
    verify_coarse_cache = std::getenv("AT_JACKSON_VERIFY_COARSE") != nullptr;
    if (std::getenv("AT_JACKSON_COARSE_PLAN"))
        throw std::runtime_error("live kernel does not accept an archived coarse plan");
    accum_config(live_batch_enabled);
    if (!live_batch_enabled)
        return;
    live_batch_budget = std::getenv("AT_JACKSON_LIVE_BYTES")
                            ? std::stoull(std::getenv("AT_JACKSON_LIVE_BYTES"))
                            : 2000000000ULL;
    live_table_limit = std::getenv("AT_JACKSON_COARSE_BYTES")
                           ? std::stoull(std::getenv("AT_JACKSON_COARSE_BYTES"))
                           : live_batch_budget;
    if (const char *p = std::getenv("AT_JACKSON_LIVE_TYPES"))
        live_batch_max = std::stoi(p);
    if (!live_batch_budget || live_batch_max < 1 || live_batch_max > 128 || !lean_end || dump_forms ||
        verify_principal_panels || verify_sparse_gram || verify_square_forms || square_forms ||
        triangular_forms || (sparse_gram_mode != 0 && sparse_gram_mode != 4) || P > 65535 ||
        new_gate_mode != 3)
        throw std::runtime_error("live numerical workspace model configuration");
}
static W live_retained_bound(const EndType &t) {
    W q = nodes[t.left].q;
    return 8 * q * q + 32 * q + sizeof(PrincipalSelection);
}
static W live_retained_bytes(const PrincipalSelection &s) {
    return sizeof(PrincipalSelection) + sizeof(int) * s.selected.capacity() +
           sizeof(U) *
               (s.gram.v.capacity() + s.triangle.v.capacity() + s.diagonal.capacity() + s.inverse.capacity());
}
static std::map<int, std::vector<std::pair<int, int>>>
live_parent_pairs(const std::vector<int> &batch, const std::vector<EndType> &types,
                  const std::vector<PrincipalSelection> &picks) {
    std::map<int, std::vector<std::pair<int, int>>> pairs;
    for (int i : batch) {
        const auto &t = types[i];
        for (int side = 0; side < 2; side++) {
            auto locs = selected_locations(side ? t.dl : t.left, picks[i].selected, side ? t.left : -1);
            std::map<int, std::vector<int>> groups;
            for (const auto &loc : locs) {
                int token = loc.original < 0 ? loc.rid : -1 - loc.original;
                for (const auto &b : rows[loc.rid].blocks)
                    groups[b.target].push_back(token);
            }
            for (auto &item : groups) {
                auto &tokens = item.second;
                std::sort(tokens.begin(), tokens.end());
                tokens.erase(std::unique(tokens.begin(), tokens.end()), tokens.end());
                auto &out = pairs[item.first];
                for (size_t a = 0; a < tokens.size(); a++)
                    for (size_t b = a; b < tokens.size(); b++)
                        out.emplace_back(tokens[a], tokens[b]);
            }
        }
    }
    for (auto &item : pairs) {
        auto &out = item.second;
        std::sort(out.begin(), out.end());
        out.erase(std::unique(out.begin(), out.end()), out.end());
    }
    return pairs;
}
static void live_selected_jobs(const std::vector<int> &jobs, const std::vector<EndType> &types, int threads,
                               std::vector<std::string> &details, const std::function<void(int, U)> &finish) {
    std::vector<PrincipalSelection> picks(types.size());
    std::vector<double> seconds(types.size());
    std::vector<uint64_t> weights(types.size());
    for (int i : jobs) {
        W q = nodes[types[i].left].q;
        weights[i] = end_matrix_weight(types[i]) + (verify_coarse_cache ? 8 * q * q : 0);
    }
    for (size_t cursor = 0; cursor < jobs.size();) {
        check();
        std::vector<int> batch;
        W retained_bound = 0, max_work = 0;
        while (cursor < jobs.size() && batch.size() < size_t(live_batch_max)) {
            int i = jobs[cursor];
            W next = retained_bound + live_retained_bound(types[i]), work = std::max<W>(max_work, weights[i]);
            if (next > live_batch_budget || work > live_batch_budget - next) {
                if (batch.empty())
                    throw std::runtime_error("single live type numerical admission");
                break;
            }
            retained_bound = next;
            max_work = work;
            batch.push_back(i);
            cursor++;
        }
        double start = elapsed();
        auto selection =
            at_weighted_jobs(batch, weights, threads, live_batch_budget - retained_bound, [&](int i) {
                reset_work();
                check();
                double begin = elapsed();
                picks[i] = select_principal(types[i].left);
                seconds[i] = elapsed() - begin;
                release_end_vector(picks[i].gram.v);
                reset_work();
            });
        W retained = 0;
        for (int i : batch) {
            W bytes = live_retained_bytes(picks[i]);
            if (bytes > live_retained_bound(types[i]))
                throw std::runtime_error("live selection capacity bound");
            retained += bytes;
        }
        live_selected_once += selection.completed;
        live_selection_peak = std::max(live_selection_peak, retained);
        live_reserved_peak = std::max<W>(live_reserved_peak, retained_bound + selection.peak_reserved);
        double selected_at = elapsed();
        W pair_count = 0;
        {
            auto pairs = live_parent_pairs(batch, types, picks);
            for (const auto &p : pairs)
                pair_count += p.second.size();
            prepare_live_coarse(pairs, threads, live_batch_budget - retained, max_work, live_table_limit);
        }
        W table = coarse_value_bytes + coarse_index_bytes;
        live_reserved_peak = std::max<W>(live_reserved_peak, retained + table + coarse_work_peak);
        double table_at = elapsed();
        auto result =
            at_weighted_jobs(batch, weights, threads, live_batch_budget - retained - table, [&](int i) {
                reset_work();
                check();
                U value = selected_trace_ready(types[i], details[i], std::move(picks[i]), seconds[i]);
                finish(i, value);
                reset_work();
            });
        live_finished_once += result.completed;
        live_reserved_peak = std::max<W>(live_reserved_peak, retained + table + result.peak_reserved);
        if (live_reserved_peak > live_batch_budget)
            throw std::runtime_error("live joint numerical reservation");
        std::ostringstream report;
        report << "{\"types\":" << batch.size() << ",\"job_indices\":";
        array(report, batch);
        report << ",\"selected_once\":" << selection.completed << ",\"finished_once\":" << result.completed
               << ",\"retained_bytes\":" << retained << ",\"retained_bound\":" << retained_bound
               << ",\"requested_pairs\":" << pair_count << ",\"table_values\":" << coarse_value_bytes
               << ",\"table_indices\":" << coarse_index_bytes << ",\"table_groups\":" << coarse_groups.size()
               << ",\"selection_work_peak\":" << selection.peak_reserved
               << ",\"table_work_peak\":" << coarse_work_peak << ",\"end_work_peak\":" << result.peak_reserved
               << ",\"selection_seconds\":" << selected_at - start
               << ",\"table_seconds\":" << table_at - selected_at
               << ",\"end_seconds\":" << elapsed() - table_at << '}';
        live_batch_reports.push_back(report.str());
        clear_coarse_cache();
        for (int i : batch)
            picks[i] = PrincipalSelection{};
    }
    if (live_selected_once != jobs.size() || live_finished_once != jobs.size())
        throw std::runtime_error("live selected/finished job count");
}
static void live_batch_output(std::ostream &out) {
    out << ",\"live_batch_enabled\":" << (live_batch_enabled ? "true" : "false")
        << ",\"live_batch_budget\":" << live_batch_budget << ",\"live_table_limit\":" << live_table_limit
        << ",\"live_batch_max\":" << live_batch_max << ",\"live_reserved_peak\":" << live_reserved_peak
        << ",\"live_selection_peak\":" << live_selection_peak
        << ",\"live_selected_once\":" << live_selected_once
        << ",\"live_finished_once\":" << live_finished_once << ",\"live_batches\":[";
    for (size_t i = 0; i < live_batch_reports.size(); i++) {
        if (i)
            out << ',';
        out << live_batch_reports[i];
    }
    out << ']';
}
