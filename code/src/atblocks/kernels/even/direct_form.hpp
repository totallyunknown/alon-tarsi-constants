// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// A^T D B = (D A)^T B. Canonically reduce D A before Binary64 GEMM.
// The weighted left input is converted once for all chunks in a product row.
#pragma once
struct DirectFormStats {
    W calls = 0, terms = 0, weighted = 0, old_weighted = 0, converted = 0, old_converted = 0, outputs = 0,
      peak = 0;
};
static bool direct_form_supported(int r) {
#ifdef ATROWS_BLAS
    return r > 0 && P > 2 && P < 65536 && W(r) <= ((W(1) << 53) - 1) / (W(P - 1) * (P - 1));
#else
    return false;
#endif
}
struct DirectFormRow {
    int r, m;
    std::vector<double> A;
    DirectFormStats stats;
    DirectFormRow(EndReadView av, const std::vector<U> &diagonal) : r(av.r), m(av.c) {
        if (!direct_form_supported(r) || m < 1 || diagonal.size() != size_t(r))
            throw std::runtime_error("direct form shape or exactness");
        if (W(r) * m > entry_limit)
            throw std::runtime_error("direct form workspace");
        A.resize(W(r) * m);
        for (int i = 0; i < r; i++)
            for (int j = 0; j < m; j++)
                A[W(i) * m + j] = mul(diagonal[i], av[W(i) * m + j]);
        stats.weighted = stats.converted = W(r) * m;
    }
    template <class Sink> void product(const std::vector<EndReadView> &views, Sink sink) {
#ifdef ATROWS_BLAS
        int n = 0;
        for (auto &v : views) {
            if (v.r != r || v.c < 1 || v.c > INT32_MAX - n)
                throw std::runtime_error("direct form right shape");
            n += v.c;
        }
        if (!n)
            throw std::runtime_error("direct form empty chunk");
        if (W(r) * m + W(r) * n + W(m) * n > entry_limit)
            throw std::runtime_error("direct form workspace");
        std::vector<double> B(W(r) * n), C(W(m) * n);
        int off = 0;
        for (auto &v : views) {
            for (int i = 0; i < r; i++)
                for (int j = 0; j < v.c; j++)
                    B[W(i) * n + off + j] = v[W(i) * v.c + j];
            off += v.c;
        }
        cblas_dgemm(CblasRowMajor, CblasTrans, CblasNoTrans, m, n, r, 1, A.data(), m, B.data(), n, 0,
                    C.data(), n);
        check();
        double bound = double(W(r) * W(P - 1) * W(P - 1));
        off = 0;
        for (size_t k = 0; k < views.size(); k++) {
            int w = views[k].c;
            for (int i = 0; i < m; i++)
                for (int j = 0; j < w; j++) {
                    double raw = C[W(i) * n + off + j];
                    if (!(raw >= 0 && raw <= bound))
                        throw std::runtime_error("direct form BLAS range");
                    W value = raw;
                    if (double(value) != raw)
                        throw std::runtime_error("direct form BLAS noninteger");
                    sink(k, i, j, U(value % P));
                }
            off += w;
        }
        stats.calls++;
        stats.terms += W(m) * r * n;
        stats.old_weighted += W(r) * n;
        stats.converted += W(r) * n;
        stats.old_converted += W(r) * (m + n);
        stats.outputs += W(m) * n;
        stats.peak = std::max<W>(stats.peak, 8 * (A.capacity() + B.capacity() + C.capacity()));
#else
        throw std::runtime_error("direct form requires BLAS");
#endif
    }
};
