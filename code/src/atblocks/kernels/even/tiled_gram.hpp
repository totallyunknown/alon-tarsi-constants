// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#include "sparse_gram.hpp"
// Full input conversion once, then one wide GEMM per row panel. Output is a
// panel, never a whole width-square matrix. No square roots of field weights.
static int tiled_gram_panel =
    std::getenv("AT_JACKSON_GRAM_PANEL") ? std::stoi(std::getenv("AT_JACKSON_GRAM_PANEL")) : 128;
static std::atomic<W> tiled_gram_peak_double_entries{0}, tiled_gram_calls{0};
static void mirror_lower_blocked(Matrix &A) {
    constexpr int tile = 32;
    U buffer[tile][tile];
    for (int a = 0; a < A.r; a += tile)
        for (int b = 0; b <= a; b += tile) {
            int rows = std::min(tile, A.r - a), cols = std::min(tile, A.r - b);
            for (int i = 0; i < rows; i++)
                for (int j = 0; j < cols; j++)
                    buffer[i][j] = A.v[W(a + i) * A.c + b + j];
            for (int j = 0; j < cols; j++)
                for (int i = 0; i < rows; i++)
                    if (a + i > b + j)
                        A.v[W(b + j) * A.c + a + i] = buffer[i][j];
        }
}
static U trace_square_blocked(const Matrix &A) {
    if (A.r != A.c)
        throw std::runtime_error("trace square shape");
    U diagonal = 0, off = 0;
    constexpr int tile = 64;
    for (int i = 0; i < A.r; i++)
        diagonal = plus(diagonal, mul(A.v[W(i) * A.c + i], A.v[W(i) * A.c + i]));
    for (int a = 0; a < A.r; a += tile)
        for (int b = 0; b <= a; b += tile)
            for (int i = a; i < std::min(a + tile, A.r); i++)
                for (int j = b; j < std::min(b + tile, A.r) && j < i; j++)
                    off = plus(off, mul(A.v[W(i) * A.c + j], A.v[W(j) * A.c + i]));
    return plus(diagonal, plus(off, off));
}
static bool tiled_or_sparse_accumulate(Matrix &answer, const Matrix &Y, const Matrix &Wm,
                                       const std::vector<int> &addresses, const std::vector<int> &owners,
                                       const Matrix &C) {
    if (sparse_gram_mode != 3 && sparse_gram_mode != 4)
        return sparse_gram_accumulate(answer, Y, Wm, addresses, owners, C);
    const int r = Y.r, width = Y.c;
    W full = W(r) * width * width;
    sparse_stats.groups++;
    sparse_stats.full_terms += full;
#ifdef ATROWS_BLAS
    bool exact = W(r) <= ((W(1) << 53) - 1) / (W(P - 1) * (P - 1));
    if (exact && full >= sparse_gram_threshold && width > tiled_gram_panel) {
        if (r != Wm.r || width != Wm.c || int(addresses.size()) != width || int(owners.size()) != width)
            throw std::runtime_error("tiled Gram dimensions");
        W entries = 2 * W(r) * width + W(std::min(tiled_gram_panel, width)) * width;
        if (entries > entry_limit)
            throw std::runtime_error("tiled Gram workspace budget");
        W old = tiled_gram_peak_double_entries.load();
        while (old < entries && !tiled_gram_peak_double_entries.compare_exchange_weak(old, entries)) {
        }
        std::vector<double> A(Y.v.begin(), Y.v.end()), B(Wm.v.begin(), Wm.v.end());
        sparse_stats.selected++;
        for (int start = 0; start < width; start += tiled_gram_panel) {
            check();
            int count = std::min(tiled_gram_panel, width - start), columns = start + count;
            std::vector<double> result(W(count) * columns);
            cblas_dgemm(CblasRowMajor, CblasTrans, CblasNoTrans, count, columns, r, 1, A.data() + start,
                        width, B.data(), width, 0, result.data(), columns);
            W terms = W(r) * count * columns;
            blas_calls++;
            blas_terms += terms;
            form_terms += terms;
            sparse_stats.actual_terms += terms;
            sparse_stats.products++;
            tiled_gram_calls++;
            for (int i = 0; i < count; i++)
                for (int j = 0; j <= start + i; j++) {
                    U factor = C.v[W(owners[start + i]) * C.c + owners[j]];
                    if (!factor)
                        continue;
                    double value = result[W(i) * columns + j];
                    W integer = value;
                    if (double(integer) != value)
                        throw std::runtime_error("tiled Gram noninteger");
                    U residue = integer % P;
                    int u = addresses[start + i], v = addresses[j];
                    if (u < v)
                        std::swap(u, v);
                    W to = W(u) * answer.c + v;
                    answer.v[to] = plus(answer.v[to], mul(factor, residue));
                }
        }
        return true;
    }
#endif
    sparse_stats.actual_terms += full;
    return false;
}
