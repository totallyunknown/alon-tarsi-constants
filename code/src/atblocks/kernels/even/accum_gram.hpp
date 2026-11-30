// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Contiguous exact modular distribution.
// Live requests; immutable read path.
// Immutable whole-parent-pair products. Preparation batches all requested
// right parents of one left parent into one rectangular exact product.
// No cache mutation, locks, eviction or matrix creation in the read path.
static bool coarse_cache_active = false, verify_coarse_cache = false;
static W coarse_cache_budget = 0, coarse_value_bytes = 0, coarse_index_bytes = 0;
static double coarse_prepare_seconds = 0;
struct CoarseGroup {
    int zid = -1;
    std::vector<int> tokens, dims;
    std::unordered_map<int, int> index;
    std::vector<W> offsets;
    std::vector<std::vector<int>> right;
    std::vector<uint16_t> narrow;
    std::vector<U> wide;
    W entries = 0;
    U at(W i) const { return narrow.empty() ? wide[i] : U(narrow[i]); }
};
static std::vector<CoarseGroup> coarse_groups;
static std::vector<int> coarse_for_z;
static W coarse_dead_tokens = 0;
static std::atomic<W> coarse_products{0}, coarse_product_terms{0}, coarse_hits{0}, coarse_misses{0},
    coarse_reads{0}, coarse_avoided_terms{0}, coarse_checks{0}, coarse_checked_entries{0};
static EndReadView coarse_view(int token, int z) {
    try {
        if (token >= 0)
            return end_shared_view(-1, token, z);
        int original = -1 - token;
        int rid = row_ids.at({original, (1 << nodes.at(original).d) - 1});
        return end_shared_view(original, rid, z);
    } catch (const std::exception &e) {
        throw std::runtime_error("coarse token " + std::to_string(token) + " z " + std::to_string(z) + ": " +
                                 e.what());
    }
}
#include "accum_products.hpp"
static const CoarseGroup *coarse_cover(int zid, const std::vector<SelectedLocation> &locs,
                                       const std::vector<int> &group, std::vector<int> &slots) {
    if (!coarse_cache_active || coarse_for_z[zid] < 0) {
        coarse_misses++;
        return nullptr;
    }
    const auto &c = coarse_groups[coarse_for_z[zid]];
    slots.resize(locs.size());
    for (int i : group) {
        int token = locs[i].original < 0 ? locs[i].rid : -1 - locs[i].original;
        auto f = c.index.find(token);
        if (f == c.index.end()) {
            coarse_misses++;
            return nullptr;
        }
        slots[i] = f->second;
    }
    int count = c.tokens.size();
    for (int i : group)
        for (int j : group)
            if (j <= i && c.offsets[W(slots[i]) * count + slots[j]] == UINT64_MAX) {
                coarse_misses++;
                return nullptr;
            }
    coarse_hits++;
    return &c;
}
static void coarse_accumulate(Matrix &answer, const CoarseGroup &cache,
                              const std::vector<SelectedLocation> &locs, const std::vector<int> &group,
                              const std::vector<int> &slots, const Matrix &C, int r) {
    int count = cache.tokens.size();
    W width = 0, reads = 0, runs = 0, run_entries = 0, vector_entries = 0, irregular = 0;
    for (int i : group)
        width += locs[i].selected.size();
    coarse_avoided_terms += W(r) * width * width;
    for (size_t ia = 0; ia < group.size(); ia++) {
        int a = group[ia], sa = slots[a];
        const auto &A = locs[a];
        for (size_t ib = 0; ib <= ia; ib++) {
            int b = group[ib], sb = slots[b];
            const auto &B = locs[b];
            U factor = mul(C.v[W(a) * C.c + b], mul(A.scalar, B.scalar));
            if (!factor)
                continue;
            W offset = cache.offsets[W(sa) * count + sb];
            bool tr = !accum_oriented && sa > sb;
            int cols = cache.dims[tr ? sa : sb];
            if (!accum_mode) {
                for (size_t i = 0; i < A.selected.size(); i++)
                    for (size_t j = 0; j < B.selected.size() && (ia != ib || j <= i); j++) {
                        auto x = A.selected[i], y = B.selected[j];
                        W at = offset + (tr ? W(y.second) * cols + x.second : W(x.second) * cols + y.second);
                        int u = x.first, v = y.first;
                        if (u < v)
                            std::swap(u, v);
                        W to = W(u) * answer.c + v;
                        answer.v[to] = plus(answer.v[to], mul(factor, cache.at(at)));
                        reads++;
                    }
                continue;
            }
            at_axpy16::Scale scale(P, factor);
            for (int i = 0; i < int(A.selected.size()); i++) {
                auto x = A.selected[i];
                int last = ia == ib ? i + 1 : int(B.selected.size());
                for (auto run : B.runs) {
                    if (run.start >= last)
                        break;
                    int len = std::min(run.count, last - run.start);
                    auto y = B.selected[run.start];
                    if (!tr && y.first + len - 1 <= x.first) {
                        vector_entries +=
                            scale.add(answer.v.data() + W(x.first) * answer.c + y.first,
                                      cache.narrow.data() + offset + W(x.second) * cols + y.second, len,
                                      accum_mode == 2);
                        runs++;
                        run_entries += len;
                        reads += len;
                    } else
                        for (int j = run.start; j < run.start + len; j++) {
                            auto z = B.selected[j];
                            W at =
                                offset + (tr ? W(z.second) * cols + x.second : W(x.second) * cols + z.second);
                            int u = x.first, v = z.first;
                            if (u < v)
                                std::swap(u, v);
                            W to = W(u) * answer.c + v;
                            answer.v[to] = scale.scalar(cache.narrow[at], answer.v[to]);
                            reads++;
                            irregular++;
                        }
                }
            }
        }
    }
    coarse_reads += reads;
    accum_runs += runs;
    accum_run_entries += run_entries;
    accum_vector_entries += vector_entries;
    accum_irregular_entries += irregular;
}
static void coarse_cache_output(std::ostream &out) {
    out << ",\"coarse_cache_active\":" << (coarse_cache_active ? "true" : "false")
        << ",\"coarse_groups\":" << coarse_groups.size() << ",\"coarse_value_bytes\":" << coarse_value_bytes
        << ",\"coarse_index_bytes\":" << coarse_index_bytes
        << ",\"coarse_prepare_seconds\":" << coarse_prepare_seconds
        << ",\"coarse_dead_tokens\":" << coarse_dead_tokens << ",\"coarse_products\":" << coarse_products
        << ",\"coarse_product_terms\":" << coarse_product_terms << ",\"coarse_hits\":" << coarse_hits
        << ",\"coarse_misses\":" << coarse_misses << ",\"coarse_reads\":" << coarse_reads
        << ",\"coarse_avoided_terms\":" << coarse_avoided_terms << ",\"coarse_checks\":" << coarse_checks
        << ",\"coarse_checked_entries\":" << coarse_checked_entries;
}
