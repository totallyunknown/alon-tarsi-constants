// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Contiguous exact modular distribution.
#include "work_queue.hpp"
static W coarse_work_peak = 0;
static void clear_coarse_cache() {
    coarse_cache_active = false;
    std::vector<CoarseGroup>().swap(coarse_groups);
    std::vector<int>().swap(coarse_for_z);
    coarse_value_bytes = coarse_index_bytes = coarse_work_peak = 0;
}
static int coarse_chunk_end(const CoarseGroup &c, int a, int r, int start, int &width) {
    W per_column = 12 * W(r) + 12 * W(c.dims[a]);
    W maxcols = std::max<W>(1, std::min<W>(65536, 64000000 / std::max<W>(1, per_column)));
    int end = start;
    width = 0;
    while (end < int(c.right[a].size()) && (end == start || W(width + c.dims[c.right[a][end]]) <= maxcols))
        width += c.dims[c.right[a][end++]];
    return end;
}
static W coarse_matrix_weight(const CoarseGroup &c, int r) {
    W bound = 0;
    for (int a = 0; a < int(c.tokens.size()); a++)
        for (int start = 0; start < int(c.right[a].size());) {
            int width;
            int end = coarse_chunk_end(c, a, r, start, width);
            // A and B: modular input plus Binary64 conversion. Product: Binary64
            // output plus modular result. The same chunk function drives allocation.
            bound = std::max<W>(bound, 12 * W(r) * c.dims[a] + 12 * W(r) * width + 12 * W(c.dims[a]) * width +
                                           8388608);
            start = end;
        }
    return bound;
}
static void prepare_live_coarse(const std::map<int, std::vector<std::pair<int, int>>> &requests, int threads,
                                W budget, W end_work_reserve, W table_limit) {
    clear_coarse_cache();
    double begin = elapsed();
    coarse_for_z.assign(nodes.size(), -1);
    if (budget < end_work_reserve)
        throw std::runtime_error("live cache work reserve");
    std::vector<uint64_t> weights;
    W largest_work = end_work_reserve;
    for (const auto &item : requests) {
        check();
        CoarseGroup c;
        c.zid = item.first;
        int r = whole_jobs.at(whole_ids.at({c.zid, false})).form.diagonal.size();
        if (!r)
            continue;
        for (auto pair : item.second) {
            c.tokens.push_back(pair.first);
            c.tokens.push_back(pair.second);
        }
        std::sort(c.tokens.begin(), c.tokens.end());
        c.tokens.erase(std::unique(c.tokens.begin(), c.tokens.end()), c.tokens.end());
        int count = c.tokens.size();
        c.dims.resize(count);
        c.right.resize(count);
        c.offsets.assign(W(count) * count, UINT64_MAX);
        std::vector<bool> live(count);
        for (int i = 0; i < count; i++) {
            int token = c.tokens[i], source = token >= 0 ? rows.at(token).source : -1 - token;
            c.index.emplace(token, i);
            c.dims[i] = nodes.at(source).q;
            if (token >= 0) {
                auto f = compose_ids.find({token, c.zid, false});
                if (f == compose_ids.end())
                    throw std::runtime_error("live composed dependency");
                live[i] = compose_jobs[f->second].shared.r == r;
            } else {
                auto f = hodge_shared.find({source, c.zid});
                live[i] = f != hodge_shared.end() && f->second.r == r;
            }
            if (live[i]) {
                auto B = coarse_view(token, c.zid);
                if (B.r != r || B.c != c.dims[i])
                    throw std::runtime_error("live factor dimensions");
            } else
                coarse_dead_tokens++;
        }
        for (auto pair : item.second) {
            int a = c.index.at(pair.first), b = c.index.at(pair.second);
            if (a > b)
                std::swap(a, b);
            if (live[a] && live[b]) {
                if (c.offsets[W(a) * count + b] != UINT64_MAX)
                    throw std::runtime_error("duplicate live pair");
                c.offsets[W(a) * count + b] = c.offsets[W(b) * count + a] = c.entries;
                c.right[a].push_back(b);
                c.entries += W(c.dims[a]) * c.dims[b];
                if (accum_oriented && a != b) {
                    c.offsets[W(b) * count + a] = c.entries;
                    c.entries += W(c.dims[a]) * c.dims[b];
                }
            }
        }
        W bytes = c.entries * sizeof(uint16_t), indices = c.offsets.capacity() * sizeof(W),
          work = coarse_matrix_weight(c, r);
        W next = coarse_value_bytes + coarse_index_bytes + bytes + indices,
          reserve = std::max(largest_work, work);
        if (!c.entries || next > table_limit || reserve > budget || next > budget - reserve)
            continue;
        // The live workspace model accepts only the packed small-field regime.
        c.narrow.resize(c.entries);
        if (c.narrow.capacity() != c.entries)
            throw std::runtime_error("live table capacity");
        coarse_for_z[c.zid] = coarse_groups.size();
        coarse_value_bytes += bytes;
        coarse_index_bytes += indices;
        coarse_groups.push_back(std::move(c));
        weights.push_back(work);
        largest_work = reserve;
    }
    std::vector<int> jobs;
    for (int i = 0; i < int(coarse_groups.size()); i++)
        jobs.push_back(i);
    std::sort(jobs.begin(), jobs.end(),
              [&](int a, int b) { return coarse_groups[a].entries > coarse_groups[b].entries; });
    auto result = at_weighted_jobs(
        jobs, weights, threads, budget - coarse_value_bytes - coarse_index_bytes, [](int id) {
            reset_work();
            auto &c = coarse_groups[id];
            const auto &diagonal = whole_jobs.at(whole_ids.at({c.zid, false})).form.diagonal;
            int r = diagonal.size(), count = c.tokens.size();
            for (int a = 0; a < count; a++)
                if (!c.right[a].empty()) {
                    check();
                    auto av = coarse_view(c.tokens[a], c.zid);
                    Matrix A(r, av.c);
                    for (W k = 0; k < A.v.size(); k++)
                        A.v[k] = av[k];
                    for (int start = 0; start < int(c.right[a].size());) {
                        int width;
                        int end = coarse_chunk_end(c, a, r, start, width);
                        Matrix B(r, width);
                        int off = 0;
                        for (int k = start; k < end; k++) {
                            int b = c.right[a][k];
                            auto bv = coarse_view(c.tokens[b], c.zid);
                            for (int row = 0; row < r; row++)
                                for (int col = 0; col < bv.c; col++)
                                    B.v[W(row) * width + off + col] =
                                        mul(diagonal[row], bv[W(row) * bv.c + col]);
                            off += bv.c;
                        }
                        auto product = dense(A.v.data(), B.v.data(), A.c, width, r, true);
                        coarse_products++;
                        coarse_product_terms += W(A.c) * width * r;
                        off = 0;
                        for (int k = start; k < end; k++) {
                            int b = c.right[a][k], w = c.dims[b];
                            W to = c.offsets[W(a) * count + b];
                            for (int row = 0; row < A.c; row++)
                                for (int col = 0; col < w; col++)
                                    c.narrow[to + W(row) * w + col] =
                                        uint16_t(product[W(row) * width + off + col]);
                            if (accum_oriented && a != b) {
                                W dest = c.offsets[W(b) * count + a];
                                constexpr int tile = 32;
                                for (int rr = 0; rr < A.c; rr += tile)
                                    for (int cc = 0; cc < w; cc += tile)
                                        for (int row = rr; row < std::min(rr + tile, A.c); row++)
                                            for (int col = cc; col < std::min(cc + tile, w); col++)
                                                c.narrow[dest + W(col) * A.c + row] =
                                                    c.narrow[to + W(row) * w + col];
                                accum_transpose_entries += W(A.c) * w;
                            }
                            off += w;
                        }
                        start = end;
                    }
                }
            std::vector<std::vector<int>>().swap(c.right);
            reset_work();
        });
    coarse_work_peak = result.peak_reserved;
    coarse_cache_active = !coarse_groups.empty();
    coarse_prepare_seconds += elapsed() - begin;
}
