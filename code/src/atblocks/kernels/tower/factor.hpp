// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Deferred finite-field symmetric elimination, retaining the legacy pivot order.
// Included after SymFactor and legacy_symmetric_factor.
#include <numeric>
static int factor_panel_size = 32;
static bool verify_factor_sequence = false;
static std::atomic<W> factor_sequence_comparisons{0}, factor_panels{0}, factor_dense_terms{0},
    factor_row_updates{0}, factor_wall_nanoseconds{0};
static SymFactor blocked_symmetric_factor(Matrix S, int panel) {
    if (S.r != S.c || panel < 1)
        throw std::runtime_error("blocked factor shape/configuration");
    int n = S.r, m = n;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < i; j++)
            if (S.v[W(i) * n + j] != S.v[W(j) * n + i])
                throw std::runtime_error("blocked factor symmetry");
    Matrix original;
    if (verify_factors)
        original = S;
    std::vector<int> active(n);
    std::iota(active.begin(), active.end(), 0);
    std::vector<U> diagonal(n);
    for (int i = 0; i < n; i++)
        diagonal[i] = S.v[W(i) * n + i];
    std::vector<U> pending, norms;
    std::vector<bool> removed(n, false);
    SymFactor result;
    result.rows.c = n;
    auto flush = [&]() {
        if (norms.empty())
            return;
        check();
        int b = norms.size();
        std::vector<int> keep;
        for (int i = 0; i < m; i++)
            if (!removed[i])
                keep.push_back(i);
        int k = keep.size();
        Matrix X(b, k), weighted(b, k), next(k, k);
        std::vector<int> next_active(k);
        for (int j = 0; j < k; j++) {
            next_active[j] = active[keep[j]];
            for (int i = 0; i < b; i++) {
                U v = pending[W(i) * m + keep[j]];
                X.v[W(i) * k + j] = v;
                weighted.v[W(i) * k + j] = mul(norms[i], v);
            }
        }
        if (k) {
            auto correction = dense(X.v.data(), weighted.v.data(), k, k, b, true);
            factor_dense_terms += W(k) * k * b;
            for (int i = 0; i < k; i++)
                for (int j = 0; j < k; j++)
                    next.v[W(i) * k + j] = minus(S.v[W(keep[i]) * m + keep[j]], correction[W(i) * k + j]);
        }
        // Dropped coordinate rows are exactly zero after their ordinary pivots.
        S = std::move(next);
        active = std::move(next_active);
        m = k;
        diagonal.resize(k);
        for (int i = 0; i < k; i++)
            diagonal[i] = S.v[W(i) * k + i];
        removed.assign(k, false);
        pending.clear();
        norms.clear();
        factor_panels++;
    };
    while (m) {
        check();
        int i = 0, j = -1;
        while (i < m && !diagonal[i])
            i++;
        if (i == m) {
            // Off-diagonal fallback is rare. Materialize the residual first, then
            // reproduce exactly the legacy first (a,b) with a>b and nonzero entry.
            if (!norms.empty()) {
                flush();
                continue;
            }
            bool found = false;
            for (int a = 0; a < m && !found; a++)
                for (int b = 0; b < a; b++)
                    if (S.v[W(a) * m + b]) {
                        i = a;
                        j = b;
                        found = true;
                        break;
                    }
            if (!found)
                break;
        }
        std::vector<U> row(m), v(m);
        U norm;
        if (j < 0) {
            std::copy_n(S.v.begin() + W(i) * m, m, row.begin());
            for (int h = 0; h < int(norms.size()); h++) {
                U f = mul(norms[h], pending[W(h) * m + i]);
                if (!f)
                    continue;
                for (int k = 0; k < m; k++)
                    row[k] = minus(row[k], mul(f, pending[W(h) * m + k]));
                factor_row_updates += m;
            }
            norm = diagonal[i];
            if (row[i] != norm)
                throw std::runtime_error("blocked factor diagonal invariant");
            removed[i] = true;
        } else {
            if (!norms.empty())
                throw std::runtime_error("unflushed isotropic fallback");
            for (int k = 0; k < m; k++)
                row[k] = plus(S.v[W(i) * m + k], S.v[W(j) * m + k]);
            norm = plus(S.v[W(i) * m + j], S.v[W(i) * m + j]);
            factor_sum_pivots++;
        }
        U inverse = inv(norm);
        for (int k = 0; k < m; k++)
            v[k] = mul(row[k], inverse);
        W offset = result.rows.v.size();
        result.rows.v.resize(offset + n, 0);
        for (int k = 0; k < m; k++)
            result.rows.v[offset + active[k]] = v[k];
        result.rows.r++;
        result.diagonal.push_back(norm);
        if (result.rows.r > n)
            throw std::runtime_error("blocked factor rank");
        for (int k = 0; k < m; k++)
            diagonal[k] = minus(diagonal[k], mul(v[k], row[k]));
        pending.insert(pending.end(), v.begin(), v.end());
        norms.push_back(norm);
        if (int(norms.size()) >= panel)
            flush();
    }
    if (verify_factors) {
        std::vector<U> got(W(n) * n);
        if (result.rows.r) {
            auto weighted = result.rows.v;
            for (int i = 0; i < result.rows.r; i++)
                for (int j = 0; j < n; j++)
                    weighted[W(i) * n + j] = mul(weighted[W(i) * n + j], result.diagonal[i]);
            got = dense(result.rows.v.data(), weighted.data(), n, n, result.rows.r, true);
        }
        if (got != original.v)
            throw std::runtime_error("blocked factor full reconstruction");
    }
    factor_count++;
    factor_ranks += result.rows.r;
    factor_dimensions += n;
    return result;
}
static SymFactor symmetric_factor(Matrix S) {
    auto start = std::chrono::steady_clock::now();
    Matrix original;
    if (verify_factor_sequence)
        original = S;
    auto result = factor_panel_size ? blocked_symmetric_factor(std::move(S), factor_panel_size)
                                    : legacy_symmetric_factor(std::move(S));
    if (verify_factor_sequence) {
        auto reference = legacy_symmetric_factor(std::move(original), false);
        if (result.rows.r != reference.rows.r || result.rows.c != reference.rows.c ||
            result.rows.v != reference.rows.v || result.diagonal != reference.diagonal)
            throw std::runtime_error("blocked/legacy complete factor sequence");
        factor_sequence_comparisons++;
    }
    factor_wall_nanoseconds +=
        std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - start)
            .count();
    return result;
}
