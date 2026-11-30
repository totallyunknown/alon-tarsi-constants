// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Sequential modular Winograd products; a consumed left operand at every leaf.
// The seven-product identities are standard (Boyer et al., arXiv:0707.2347).
// This schedule recomputes short sums to keep only two child inputs alive.
#pragma once
#include "stream_wino_leaf.hpp"
struct StreamWinoStats {
    W nodes = 0, leaves = 0, leaf_terms = 0, combination_entries = 0, accumulated_entries = 0;
    W live_temporary = 0, peak_temporary = 0;
};
struct StreamWinoScope {
    StreamWinoStats &s;
    W bytes;
    StreamWinoScope(StreamWinoStats &state, W size) : s(state), bytes(size) {
        s.live_temporary += bytes;
        s.peak_temporary = std::max(s.peak_temporary, s.live_temporary);
    }
    ~StreamWinoScope() { s.live_temporary -= bytes; }
};
static W stream_wino_bound(int q, int levels, int panel) {
    if (!q)
        return 0;
    if (!levels || q < 2)
        return 8 * W(q) * q + 16 * W(std::min(q, panel)) * q;
    int h = (q + 1) / 2;
    return 4 * W(q) * q + 8 * W(h) * h + stream_wino_bound(h, levels - 1, panel);
}
// Quadrant indices 0,1,2,3 = top-left, top-right, bottom-left, bottom-right.
static Matrix stream_wino_combine(const Matrix &A, const int (&coeff)[4], StreamWinoStats &s) {
    int q = A.r, h = (q + 1) / 2;
    Matrix X(h, h);
    for (int v = 0; v < 4; v++)
        if (coeff[v]) {
            int row = (v / 2) * h, col = (v % 2) * h;
            s.combination_entries += W(std::min(h, q - row)) * std::min(h, q - col);
            for (int i = 0; i < h && row + i < q; i++)
                for (int j = 0; j < h && col + j < q; j++) {
                    U value = A.v[W(row + i) * q + col + j];
                    auto &x = X.v[W(i) * h + j];
                    x = coeff[v] > 0 ? plus(x, value) : minus(x, value);
                }
        }
    return X;
}
static Matrix multiply_stream_winograd(Matrix left, const Matrix &right, int levels, StreamWinoStats &s,
                                       int requested_panel = 0) {
    if (levels < 0 || levels > 2 || left.r != left.c || right.r != right.c || left.r != right.r)
        throw std::runtime_error("stream Winograd shape or depth");
    if (!requested_panel)
        requested_panel = end_panel;
    if (requested_panel < 1 || requested_panel > 4096)
        throw std::runtime_error("stream Winograd leaf panel");
    int q = left.r;
    if (!q)
        return left;
    if (!levels || q < 2 || P >= 65536) {
        W bytes = 4 * W(q) * q;
#ifdef ATROWS_BLAS
        if (W(q) <= ((W(1) << 53) - 1) / (W(P - 1) * (P - 1)) && W(q) * q * q >= dense_threshold)
            bytes = 8 * W(q) * q + 16 * W(std::min(q, requested_panel)) * q;
#endif
        StreamWinoScope leaf(s, bytes);
        s.leaves++;
        s.leaf_terms += W(q) * q * q;
        return stream_wino_leaf(std::move(left), right, requested_panel);
    }
    s.nodes++;
    int h = (q + 1) / 2;
    Matrix C(q, q);
    StreamWinoScope output(s, sizeof(U) * C.v.capacity());
    static const int ac[7][4] = {{1, 0, 0, 0}, {0, 1, 0, 0},  {1, 1, -1, -1}, {0, 0, 0, 1},
                                 {0, 0, 1, 1}, {-1, 0, 1, 1}, {1, 0, -1, 0}};
    static const int bc[7][4] = {{1, 0, 0, 0},  {0, 0, 1, 0},  {0, 0, 0, 1}, {1, -1, -1, 1},
                                 {-1, 1, 0, 0}, {1, -1, 0, 1}, {0, -1, 0, 1}};
    static const int cc[7][4] = {{1, 1, 1, 1}, {1, 0, 0, 0}, {0, 1, 0, 0}, {0, 0, -1, 0},
                                 {0, 1, 0, 1}, {0, 1, 1, 1}, {0, 0, 1, 1}};
    for (int product = 0; product < 7; product++) {
        check();
        auto X = stream_wino_combine(left, ac[product], s);
        auto Y = stream_wino_combine(right, bc[product], s);
        W child_bytes = sizeof(U) * (X.v.capacity() + Y.v.capacity());
        StreamWinoScope inputs(s, child_bytes);
        auto Z = multiply_stream_winograd(std::move(X), Y, levels - 1, s, requested_panel);
        if (sizeof(U) * (Z.v.capacity() + Y.v.capacity()) != child_bytes)
            throw std::runtime_error("stream Winograd capacity changed");
        for (int v = 0; v < 4; v++)
            if (cc[product][v]) {
                int row = (v / 2) * h, col = (v % 2) * h;
                s.accumulated_entries += W(std::min(h, q - row)) * std::min(h, q - col);
                for (int i = 0; i < h && row + i < q; i++)
                    for (int j = 0; j < h && col + j < q; j++) {
                        U value = Z.v[W(i) * h + j];
                        auto &c = C.v[W(row + i) * q + col + j];
                        c = cc[product][v] > 0 ? plus(c, value) : minus(c, value);
                    }
            }
    }
    return C;
}
