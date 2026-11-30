// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
static Matrix stream_wino_leaf(Matrix left, const Matrix &right, int requested_panel) {
    if (left.c != right.r || right.r != right.c)
        throw std::runtime_error("in-place end product shape");
    int m = left.r, n = right.c, k = left.c;
#ifdef ATROWS_BLAS
    if (W(k) <= ((W(1) << 53) - 1) / (W(P - 1) * (P - 1)) && W(m) * n * k >= dense_threshold) {
        int panel = std::min(requested_panel, m);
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
