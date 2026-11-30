// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Compute only nonzero owner blocks in one triangle; one rectangular product
// per owner bundles all earlier nonzero neighbours. No cross-type cache.
static int sparse_gram_mode =
    std::getenv("AT_JACKSON_SPARSE_GRAM") ? std::stoi(std::getenv("AT_JACKSON_SPARSE_GRAM")) : 0;
static bool verify_sparse_gram = std::getenv("AT_JACKSON_VERIFY_SPARSE_GRAM") != nullptr;
static W sparse_gram_threshold = std::getenv("AT_JACKSON_SPARSE_THRESHOLD")
                                     ? std::stoull(std::getenv("AT_JACKSON_SPARSE_THRESHOLD"))
                                     : 65536;
struct SparseGramStats {
    W groups = 0, selected = 0, full_terms = 0, live_full_terms = 0, triangle_terms = 0, actual_terms = 0,
      products = 0, zero_owner_pairs = 0, owner_pairs = 0;
};
static thread_local SparseGramStats sparse_stats;
static std::atomic<W> sparse_groups{0}, sparse_selected{0}, sparse_full_terms{0}, sparse_live_full_terms{0},
    sparse_triangle_terms{0}, sparse_actual_terms{0}, sparse_products{0}, sparse_zero_owner_pairs{0},
    sparse_owner_pairs{0}, sparse_comparisons{0}, sparse_compared_entries{0};
static void collect_sparse_stats() {
    sparse_groups += sparse_stats.groups;
    sparse_selected += sparse_stats.selected;
    sparse_full_terms += sparse_stats.full_terms;
    sparse_live_full_terms += sparse_stats.live_full_terms;
    sparse_triangle_terms += sparse_stats.triangle_terms;
    sparse_actual_terms += sparse_stats.actual_terms;
    sparse_products += sparse_stats.products;
    sparse_zero_owner_pairs += sparse_stats.zero_owner_pairs;
    sparse_owner_pairs += sparse_stats.owner_pairs;
}
// Y and W have contiguous columns by owner. W=diag(F)*Y. C is symmetric.
// Every pair of different owners is evaluated once; within one owner a full
// Gram block is evaluated, but only its triangle is accumulated.
static bool sparse_gram_accumulate(Matrix &answer, const Matrix &Y, const Matrix &Wm,
                                   const std::vector<int> &addresses, const std::vector<int> &owners,
                                   const Matrix &C) {
    struct Block {
        int owner, start, width;
    };
    std::vector<Block> blocks;
    if (Y.r != Wm.r || Y.c != Wm.c || int(addresses.size()) != Y.c || owners.size() != addresses.size())
        throw std::runtime_error("sparse Gram dimensions");
    for (int j = 0; j < Y.c;) {
        int end = j + 1;
        while (end < Y.c && owners[end] == owners[j])
            end++;
        blocks.push_back({owners[j], j, end - j});
        j = end;
    }
    W full = W(Y.r) * Y.c * Y.c, triangle = 0, live = 0;
    for (int a = 0; a < int(blocks.size()); a++)
        for (int b = 0; b <= a; b++) {
            const auto &A = blocks[a];
            const auto &B = blocks[b];
            sparse_stats.owner_pairs++;
            if (!C.v[W(A.owner) * C.c + B.owner]) {
                sparse_stats.zero_owner_pairs++;
                continue;
            }
            W terms = W(Y.r) * A.width * B.width;
            triangle += terms;
            live += (a == b ? terms : 2 * terms);
        }
    sparse_stats.groups++;
    sparse_stats.full_terms += full;
    sparse_stats.live_full_terms += live;
    sparse_stats.triangle_terms += triangle;
    if (sparse_gram_mode == 2 && (full < sparse_gram_threshold || triangle * 10 > full * 7)) {
        sparse_stats.actual_terms += full;
        return false;
    }
    sparse_stats.selected++;
    sparse_stats.actual_terms += triangle;
    for (int a = 0; a < int(blocks.size()); a++) {
        check();
        const auto &A = blocks[a];
        int width = 0;
        std::vector<int> neighbours;
        for (int b = 0; b <= a; b++)
            if (C.v[W(A.owner) * C.c + blocks[b].owner]) {
                neighbours.push_back(b);
                width += blocks[b].width;
            }
        if (!width)
            continue;
        Matrix X(Y.r, A.width), Z(Y.r, width);
        for (int k = 0; k < Y.r; k++)
            std::copy_n(Y.v.begin() + W(k) * Y.c + A.start, A.width, X.v.begin() + W(k) * A.width);
        int col = 0;
        for (int b : neighbours) {
            const auto &B = blocks[b];
            U factor = C.v[W(A.owner) * C.c + B.owner];
            for (int k = 0; k < Y.r; k++)
                for (int j = 0; j < B.width; j++)
                    Z.v[W(k) * width + col + j] = mul(factor, Wm.v[W(k) * Wm.c + B.start + j]);
            col += B.width;
        }
        auto values = dense(X.v.data(), Z.v.data(), A.width, width, Y.r, true);
        W terms = W(Y.r) * A.width * width;
        form_terms += terms;
        sparse_stats.products++;
        col = 0;
        for (int b : neighbours) {
            const auto &B = blocks[b];
            for (int i = 0; i < A.width; i++)
                for (int j = 0; j < B.width && (a != b || j <= i); j++) {
                    int u = addresses[A.start + i], v = addresses[B.start + j];
                    if (u < v)
                        std::swap(u, v);
                    W to = W(u) * answer.c + v;
                    answer.v[to] = plus(answer.v[to], values[W(i) * width + col + j]);
                }
            col += B.width;
        }
    }
    return true;
}
