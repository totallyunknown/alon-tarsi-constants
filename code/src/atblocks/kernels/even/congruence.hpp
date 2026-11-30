// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Whole trailing-row updates in congruence solves.
// Tiled exact symmetric updates.
#include "sym_update.hpp"
// Exact unit-lower congruence, analogous to the standard SYGST reduction.
// No positive definiteness or square roots: diagonal LDL weights stay separate.
static std::atomic<W> congruence_calls{0}, congruence_checks{0}, congruence_checked_entries{0};
static std::atomic<W> congruence_dense_terms{0}, congruence_scalar_terms{0};

// Left unit-lower solve in a trailing block of the original L. Rectangular
// updates use the same exact dense backend as the existing LDL solver.
#include "wide_close.hpp"
static void congruence_left_solve(const Matrix &L, int offset, Matrix &B, int panel) {
    int n = B.r, m = B.c;
    W terms = 0, updates = 0, old_updates = 0, products = 0, max_rows = 0, scratch = 0;
    for (int start = 0; start < n; start += panel) {
        check();
        int end = std::min(n, start + panel);
        for (int i = start; i < end; i++)
            for (int k = start; k < i; k++) {
                U x = L.v[W(offset + i) * L.c + offset + k];
                if (x) {
                    for (int j = 0; j < m; j++)
                        B.v[W(i) * m + j] = minus(B.v[W(i) * m + j], mul(x, B.v[W(k) * m + j]));
                    terms += m;
                }
            }
        int step = wide_close_enabled ? std::max(1, n) : 128;
        for (int row = end; row < n; row += step) {
            int h = std::min(step, n - row);
            Matrix A(h, end - start);
            for (int i = 0; i < h; i++)
                std::copy_n(L.v.begin() + W(offset + row + i) * L.c + offset + start, A.c,
                            A.v.begin() + W(i) * A.c);
            auto update = dense(A.v.data(), B.v.data() + W(start) * m, h, m, A.c);
            congruence_dense_terms += W(h) * m * A.c;
            updates++;
            old_updates += (h + 127) / 128;
            products += W(h) * m * A.c;
            max_rows = std::max<W>(max_rows, h);
            scratch = std::max<W>(scratch, 12 * W(h) * A.c + 8 * W(A.c) * m + 12 * W(h) * m);
            for (W i = 0; i < update.size(); i++)
                B.v[W(row) * m + i] = minus(B.v[W(row) * m + i], update[i]);
        }
    }
    congruence_scalar_terms += terms;
    wide_close_solves++;
    wide_close_updates += updates;
    wide_close_old_updates += old_updates;
    wide_close_terms += products;
    wide_close_peak(wide_close_max_rows, max_rows);
    wide_close_peak(wide_close_scratch_peak, scratch);
}

// Transform one small diagonal block, storing only its lower triangle until
// the final reflection. Completed columns are solved against their entire
// trailing unit-lower block; later diagonal steps do not revisit them.
static Matrix congruence_diagonal(const Matrix &L, int offset, Matrix A) {
    int n = A.r;
    U half = (P + 1) / 2;
    std::vector<U> v(n);
    W terms = 0;
    for (int k = 0; k < n; k++) {
        U h = mul(half, A.v[W(k) * n + k]);
        terms++;
        for (int i = k + 1; i < n; i++) {
            v[i] = minus(A.v[W(i) * n + k], mul(h, L.v[W(offset + i) * L.c + offset + k]));
            terms++;
        }
        for (int i = k + 1; i < n; i++)
            for (int j = k + 1; j <= i; j++) {
                U delta = plus(mul(L.v[W(offset + i) * L.c + offset + k], v[j]),
                               mul(v[i], L.v[W(offset + j) * L.c + offset + k]));
                A.v[W(i) * n + j] = minus(A.v[W(i) * n + j], delta);
                terms += 2;
            }
        for (int i = k + 1; i < n; i++) {
            U value = minus(v[i], mul(h, L.v[W(offset + i) * L.c + offset + k]));
            terms++;
            for (int j = k + 1; j < i; j++) {
                value = minus(value, mul(L.v[W(offset + i) * L.c + offset + j], A.v[W(j) * n + k]));
                terms++;
            }
            A.v[W(i) * n + k] = value;
        }
    }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < i; j++)
            A.v[W(j) * n + i] = A.v[W(i) * n + j];
    congruence_scalar_terms += terms;
    return A;
}

static Matrix unit_lower_congruence(const Matrix &L, Matrix A, int panel = 32) {
    if (P < 3 || !(P & 1) || panel < 1 || panel > 256 || L.r != L.c || A.r != A.c || A.r != L.r)
        throw std::runtime_error("unit congruence configuration");
    int n = A.r;
    for (int i = 0; i < n; i++)
        if (L.v[W(i) * n + i] != 1)
            throw std::runtime_error("unit congruence diagonal");
    U half = (P + 1) / 2;
    W terms = 0;
    for (int start = 0; start < n; start += panel) {
        check();
        int b = std::min(panel, n - start), end = start + b, t = n - end;
        Matrix H(b, b);
        for (int i = 0; i < b; i++)
            for (int j = 0; j <= i; j++)
                H.v[W(i) * b + j] = A.v[W(start + i) * n + start + j];
        H = congruence_diagonal(L, start, std::move(H));
        for (int i = 0; i < b; i++)
            for (int j = 0; j <= i; j++)
                A.v[W(start + i) * n + start + j] = H.v[W(i) * b + j];
        if (!t)
            continue;
        Matrix Y(t, b), C(t, b);
        for (int i = 0; i < t; i++)
            for (int j = 0; j < b; j++) {
                C.v[W(i) * b + j] = L.v[W(end + i) * n + start + j];
                U value = A.v[W(end + i) * n + start + j];
                for (int k = 0; k < j; k++) {
                    value = minus(value, mul(Y.v[W(i) * b + k], L.v[W(start + j) * n + start + k]));
                    terms++;
                }
                Y.v[W(i) * b + j] = value;
            }
        // R=C*H is reused in the two half updates; no second symmetric product.
        auto R = dense(C.v.data(), H.v.data(), t, b, b);
        congruence_dense_terms += W(t) * b * b;
        for (W i = 0; i < Y.v.size(); i++) {
            R[i] = mul(half, R[i]);
            Y.v[i] = minus(Y.v[i], R[i]);
            terms++;
        }
        if (symupdate_enabled) {
            symmetric_update_tiled(A, end, Y, C);
            congruence_dense_terms += W(t) * t * b;
        } else {
            Matrix CT = transpose(C);
            auto V = dense(Y.v.data(), CT.v.data(), t, t, b);
            congruence_dense_terms += W(t) * t * b;
            for (int i = 0; i < t; i++)
                for (int j = 0; j <= i; j++)
                    A.v[W(end + i) * n + end + j] =
                        minus(A.v[W(end + i) * n + end + j], plus(V[W(i) * t + j], V[W(j) * t + i]));
        }
        for (W i = 0; i < Y.v.size(); i++)
            Y.v[i] = minus(Y.v[i], R[i]);
        std::vector<U>().swap(R);
        std::vector<U>().swap(C.v);
        std::vector<U>().swap(H.v);
        congruence_left_solve(L, end, Y, panel);
        for (int i = 0; i < t; i++)
            std::copy_n(Y.v.begin() + W(i) * b, b, A.v.begin() + W(end + i) * n + start);
    }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < i; j++)
            A.v[W(j) * n + i] = A.v[W(i) * n + j];
    congruence_scalar_terms += terms;
    congruence_calls++;
    return A;
}

static Matrix congruence_ldl_solve(const PrincipalSelection &pick, Matrix A, int panel, bool verify) {
    Matrix original;
    if (verify)
        original = A;
    Matrix H = unit_lower_congruence(pick.triangle, std::move(A), panel);
    if (verify) {
        // Independently certify L*H*L^T=A entry by entry, before row scaling.
        auto rebuilt = multiply(multiply(pick.triangle, H), transpose(pick.triangle));
        if (rebuilt.v != original.v)
            throw std::runtime_error("whole congruence reconstruction");
        congruence_checks++;
        congruence_checked_entries += H.v.size();
    }
    for (int i = 0; i < H.r; i++)
        for (int j = 0; j < H.c; j++)
            H.v[W(i) * H.c + j] = mul(pick.inverse[i], H.v[W(i) * H.c + j]);
    return H;
}
