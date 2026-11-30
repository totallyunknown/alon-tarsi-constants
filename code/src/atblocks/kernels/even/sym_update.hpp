// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// A -= Y*C^T + C*Y^T on the lower triangle of one trailing block.
// The diagonal tiles compute V once and read V+V^T. Each off-diagonal
// tile computes its two distinct products. Exactly t*t*b dot terms overall.
static bool symupdate_enabled = true;
static int symupdate_tile = 512;
static std::atomic<W> symupdate_calls{0}, symupdate_tiles{0}, symupdate_terms{0}, symupdate_blas_calls{0},
    symupdate_scalar_calls{0};
static std::atomic<W> symupdate_max_bytes{0}, symupdate_old_max_bytes{0}, symupdate_full_entries_avoided{0};
static void symupdate_config() {
    if (const char *s = std::getenv("AT_JACKSON_SYMUPDATE")) {
        std::string v = s;
        if (v != "0" && v != "1")
            throw std::runtime_error("symmetric update flag");
        symupdate_enabled = v == "1";
    }
    if (const char *s = std::getenv("AT_JACKSON_SYMUPDATE_TILE"))
        symupdate_tile = std::stoi(s);
    if (symupdate_tile < 1 || symupdate_tile > 4096)
        throw std::runtime_error("symmetric update tile");
}
static void symupdate_peak(std::atomic<W> &peak, W value) {
    W old = peak.load();
    while (old < value && !peak.compare_exchange_weak(old, value)) {
    };
}
static void symmetric_update_tiled(Matrix &A, int offset, const Matrix &Y, const Matrix &C) {
    int t = Y.r, b = Y.c;
    if (t < 1 || b < 1 || b > 256 || C.r != t || C.c != b || A.r != A.c || offset < 0 || offset + t > A.r ||
        P < 131 || P >= 65536 || symupdate_tile < 1 || symupdate_tile > 4096)
        throw std::runtime_error("symmetric update shape or field");
    W limit = 2 * W(b) * (P - 1) * (P - 1);
    if (limit >= (W(1) << 53))
        throw std::runtime_error("symmetric update exactness");
    int tile = std::min(t, symupdate_tile);
    W entries = 2 * W(t) * b + W(tile) * tile;
    if (entries > entry_limit)
        throw std::runtime_error("symmetric update workspace");
    std::vector<double> y(Y.v.begin(), Y.v.end()), c(C.v.begin(), C.v.end()), v(W(tile) * tile);
    if (y.capacity() != W(t) * b || c.capacity() != W(t) * b || v.capacity() != W(tile) * tile)
        throw std::runtime_error("symmetric update capacity");
    const W reciprocal = UINT64_MAX / P;
    auto residue = [&](double value) -> U {
        if (!(value >= 0 && value <= double(limit)))
            throw std::runtime_error("symmetric update range");
        W integer = value;
        if (double(integer) != value)
            throw std::runtime_error("symmetric update noninteger");
        W quotient = (__uint128_t(integer) * reciprocal) >> 64, r = integer - quotient * P;
        return r >= P ? r - P : r;
    };
    W terms = 0, tiles = 0, bcalls = 0, scalls = 0;
    for (int row = 0; row < t; row += tile) {
        int h = std::min(tile, t - row);
        for (int col = 0; col <= row; col += tile) {
            check();
            int w = std::min(tile, t - col);
            bool diagonal = row == col;
#ifdef ATROWS_BLAS
            if (W(h) * w * b >= 10000) {
                cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans, h, w, b, 1, y.data() + W(row) * b, b,
                            c.data() + W(col) * b, b, 0, v.data(), w);
                bcalls++;
                if (!diagonal) {
                    cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans, h, w, b, 1, c.data() + W(row) * b, b,
                                y.data() + W(col) * b, b, 1, v.data(), w);
                    bcalls++;
                }
            } else
#endif
            {
                for (int i = 0; i < h; i++)
                    for (int j = 0; j < w; j++) {
                        W sum = 0;
                        for (int k = 0; k < b; k++)
                            sum += W(Y.v[W(row + i) * b + k]) * C.v[W(col + j) * b + k];
                        if (!diagonal)
                            for (int k = 0; k < b; k++)
                                sum += W(C.v[W(row + i) * b + k]) * Y.v[W(col + j) * b + k];
                        v[W(i) * w + j] = double(sum);
                    }
                scalls += diagonal ? 1 : 2;
            }
            for (int i = 0; i < h; i++)
                for (int j = 0; j < (diagonal ? i + 1 : w); j++) {
                    double value = v[W(i) * w + j];
                    if (diagonal)
                        value += v[W(j) * w + i];
                    W at = W(offset + row + i) * A.c + offset + col + j;
                    A.v[at] = minus(A.v[at], residue(value));
                }
            terms += W(h) * w * b * (diagonal ? 1 : 2);
            tiles++;
        }
    }
    if (terms != W(t) * t * b)
        throw std::runtime_error("symmetric update product partition");
    symupdate_calls++;
    symupdate_tiles += tiles;
    symupdate_terms += terms;
    symupdate_blas_calls += bcalls;
    symupdate_scalar_calls += scalls;
    symupdate_full_entries_avoided += W(t) * t;
    symupdate_peak(symupdate_max_bytes, 8 * entries);
    symupdate_peak(symupdate_old_max_bytes, 12 * W(t) * t + 20 * W(t) * b);
}
static void symupdate_output(std::ostream &out) {
    out << ",\"symupdate_enabled\":" << (symupdate_enabled ? "true" : "false")
        << ",\"symupdate_tile\":" << symupdate_tile << ",\"symupdate_calls\":" << symupdate_calls
        << ",\"symupdate_tiles\":" << symupdate_tiles << ",\"symupdate_terms\":" << symupdate_terms
        << ",\"symupdate_blas_calls\":" << symupdate_blas_calls
        << ",\"symupdate_scalar_calls\":" << symupdate_scalar_calls
        << ",\"symupdate_max_bytes\":" << symupdate_max_bytes
        << ",\"symupdate_old_max_bytes\":" << symupdate_old_max_bytes
        << ",\"symupdate_full_entries_avoided\":" << symupdate_full_entries_avoided;
}
