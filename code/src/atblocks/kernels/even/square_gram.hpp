// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Exact weighted Gram matrices over an odd prime field. Standard square-class
// decomposition; no assumption that all weights themselves have square roots.
struct SquareClasses {
    U tau = 0, inverse_tau = 0;
    std::vector<U> table;
    void init() {
        if (P < 3 || !(P & 1))
            throw std::runtime_error("square classes need an odd prime");
        tau = 2;
        while (power(tau, (P - 1) / 2) != P - 1)
            tau++;
        inverse_tau = inv(tau);
        table.clear();
        if (P < 65536) {
            table.resize(P, P);
            table[0] = 0;
            for (U a = 1; a <= (P - 1) / 2; a++)
                table[mul(a, a)] = a;
        }
    }
    U root(U a) const {
        if (!table.empty())
            return table[a];
        if (!a)
            return 0;
        if (P % 4 == 3) {
            U x = power(a, (W(P) + 1) / 4);
            return mul(x, x) == a ? x : P;
        }
        if (power(a, (P - 1) / 2) != 1)
            return P;
        // Tonelli-Shanks for the other large odd primes.
        W q = P - 1;
        int s = 0;
        while (!(q & 1)) {
            q >>= 1;
            s++;
        }
        U c = power(tau, q), x = power(a, (q + 1) / 2), t = power(a, q);
        int m = s;
        while (t != 1) {
            int i = 1;
            U u = mul(t, t);
            while (i < m && u != 1) {
                u = mul(u, u);
                i++;
            }
            if (i == m)
                throw std::runtime_error("square root invariant");
            U b = power(c, W(1) << (m - i - 1));
            x = mul(x, b);
            c = mul(b, b);
            t = mul(t, c);
            m = i;
        }
        if (mul(x, x) != a)
            throw std::runtime_error("square root check");
        return x;
    }
};
struct SquareWeights {
    std::vector<int> row[2];
    std::vector<U> roots[2];
    SquareWeights() = default;
    SquareWeights(const std::vector<U> &diagonal, const SquareClasses &f) {
        for (int k = 0; k < int(diagonal.size()); k++)
            if (U d = diagonal[k]) {
                U a = f.root(d);
                int c = 0;
                if (a == P) {
                    a = f.root(mul(d, f.inverse_tau));
                    c = 1;
                }
                if (a == P || mul(mul(a, a), c ? f.tau : 1) != d)
                    throw std::runtime_error("diagonal square-class factor");
                row[c].push_back(k);
                roots[c].push_back(a);
            }
    }
};
static std::atomic<W> square_gram_calls{0}, square_gram_terms{0}, square_gram_blas_calls{0},
    square_gram_limb_products{0};
// Only the lower triangle is meaningful. The upper triangle stays zero.
static Matrix symmetric_gram(const Matrix &X) {
    int k = X.r, n = X.c;
    Matrix out(n, n);
    if (!k || !n)
        return out;
    W terms = W(k) * n * (n + 1) / 2;
    square_gram_calls++;
    square_gram_terms += terms;
    check();
#ifdef ATROWS_BLAS
    if (terms >= dense_threshold) {
        if (W(k) * n + W(n) * n > entry_limit)
            throw std::runtime_error("symmetric BLAS workspace budget");
        W square = W(P - 1) * (P - 1);
        if (W(k) <= ((W(1) << 53) - 1) / square) {
            std::vector<double> a(X.v.begin(), X.v.end()), c(W(n) * n);
            cblas_dsyrk(CblasRowMajor, CblasLower, CblasTrans, n, k, 1, a.data(), n, 0, c.data(), n);
            check();
            for (int i = 0; i < n; i++)
                for (int j = 0; j <= i; j++) {
                    W at = W(i) * n + j;
                    W v = c[at];
                    if (double(v) != c[at])
                        throw std::runtime_error("noninteger symmetric BLAS");
                    out.v[at] = v % P;
                }
            square_gram_blas_calls++;
            square_gram_limb_products++;
            return out;
        }
        constexpr W max_digit_sum = 98302;
        if (W(k) > ((W(1) << 53) - 1) / (max_digit_sum * max_digit_sum))
            throw std::runtime_error("symmetric BLAS exactness bound");
        // Sequential conversions keep only one double input and two output arrays.
        std::vector<double> a(W(k) * n), c(W(n) * n), low(W(n) * n);
        for (W i = 0; i < a.size(); i++)
            a[i] = X.v[i] & 65535;
        cblas_dsyrk(CblasRowMajor, CblasLower, CblasTrans, n, k, 1, a.data(), n, 0, low.data(), n);
        check();
        for (W i = 0; i < a.size(); i++)
            a[i] = X.v[i] >> 16;
        cblas_dsyrk(CblasRowMajor, CblasLower, CblasTrans, n, k, 1, a.data(), n, 0, c.data(), n);
        check();
        U radix = 65536, radix2 = mul(radix, radix);
        for (int i = 0; i < n; i++)
            for (int j = 0; j <= i; j++) {
                W at = W(i) * n + j, l = low[at], h = c[at];
                if (double(l) != low[at] || double(h) != c[at])
                    throw std::runtime_error("noninteger symmetric limbs");
                low[at] += c[at];
                out.v[at] = plus(l % P, mul(h % P, radix2));
            }
        for (W i = 0; i < a.size(); i++)
            a[i] = (X.v[i] & 65535) + (X.v[i] >> 16);
        cblas_dsyrk(CblasRowMajor, CblasLower, CblasTrans, n, k, 1, a.data(), n, 0, c.data(), n);
        check();
        for (int i = 0; i < n; i++)
            for (int j = 0; j <= i; j++) {
                W at = W(i) * n + j, s = c[at], lh = low[at];
                if (double(s) != c[at] || s < lh)
                    throw std::runtime_error("noninteger symmetric cross limb");
                out.v[at] = plus(out.v[at], mul((s - lh) % P, radix));
            }
        square_gram_blas_calls++;
        square_gram_limb_products += 3;
        return out;
    }
#endif
    for (int h = 0; h < k; h++) {
        check();
        for (int i = 0; i < n; i++) {
            U a = X.v[W(h) * n + i];
            if (a)
                for (int j = 0; j <= i; j++)
                    out.v[W(i) * n + j] = plus(out.v[W(i) * n + j], mul(a, X.v[W(h) * n + j]));
        }
    }
    return out;
}
static Matrix square_weighted_gram(const Matrix &Y, const SquareWeights &weights, U tau) {
    Matrix result(Y.c, Y.c);
    for (int c = 0; c < 2; c++)
        if (!weights.row[c].empty()) {
            Matrix X(weights.row[c].size(), Y.c);
            for (int k = 0; k < X.r; k++)
                for (int j = 0; j < X.c; j++)
                    X.v[W(k) * X.c + j] = mul(weights.roots[c][k], Y.v[W(weights.row[c][k]) * Y.c + j]);
            auto gram = symmetric_gram(X);
            U factor = c ? tau : 1;
            for (int i = 0; i < Y.c; i++)
                for (int j = 0; j <= i; j++) {
                    W at = W(i) * Y.c + j;
                    result.v[at] = plus(result.v[at], mul(factor, gram.v[at]));
                }
        }
    return result;
}
