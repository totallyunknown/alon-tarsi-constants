// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
static std::pair<Matrix, Matrix> unit_lower_cached_congruence_pair(const Matrix &L, Matrix A, Matrix B,
                                                                   int panel) {
    if (P < 3 || !(P & 1) || panel < 1 || panel > 256 || L.r != L.c || A.r != A.c || A.r != L.r ||
        B.r != A.r || B.c != A.c)
        throw std::runtime_error("paired congruence configuration");
    if (!close_inverse_mode)
        return unit_lower_congruence_pair(L, std::move(A), std::move(B), panel);
    int n = A.r;
    for (int i = 0; i < n; i++)
        if (L.v[W(i) * n + i] != 1)
            throw std::runtime_error("paired congruence diagonal");
    CloseInverses cache(L, panel);
    U half = (P + 1) / 2;
    W terms = 0, products = 0, joined = 0;
    Matrix *forms[2] = {&A, &B};
    for (int start = 0; start < n; start += panel) {
        check();
        int b = std::min(panel, n - start), end = start + b, t = n - end;
        Matrix H[2];
        for (int side = 0; side < 2; side++) {
            H[side] = Matrix(b, b);
            auto &F = *forms[side];
            for (int i = 0; i < b; i++)
                for (int j = 0; j <= i; j++)
                    H[side].v[W(i) * b + j] = F.v[W(start + i) * n + start + j];
            H[side] = cached_congruence_diagonal(L, start, std::move(H[side]), cache);
            for (int i = 0; i < b; i++)
                for (int j = 0; j <= i; j++)
                    F.v[W(start + i) * n + start + j] = H[side].v[W(i) * b + j];
        }
        if (!t)
            continue;
        Matrix Y(t, 2 * b), C(t, b), HC(b, 2 * b);
        for (int i = 0; i < b; i++)
            for (int side = 0; side < 2; side++)
                std::copy_n(H[side].v.begin() + W(i) * b, b, HC.v.begin() + W(i) * 2 * b + side * b);
        for (int i = 0; i < t; i++)
            for (int j = 0; j < b; j++)
                C.v[W(i) * b + j] = L.v[W(end + i) * n + start + j];
        if (close_inverse_mode == 2) {
            auto inverseT = transpose(cache.at(start));
            for (int side = 0; side < 2; side++) {
                Matrix rhs(t, b);
                for (int i = 0; i < t; i++)
                    std::copy_n(forms[side]->v.begin() + W(end + i) * n + start, b, rhs.v.begin() + W(i) * b);
                auto solved = dense(rhs.v.data(), inverseT.v.data(), t, b, b);
                for (int i = 0; i < t; i++)
                    std::copy_n(solved.begin() + W(i) * b, b, Y.v.begin() + W(i) * 2 * b + side * b);
                close_inverse_right_calls++;
                close_inverse_terms += W(t) * b * b;
                congruence_dense_terms += W(t) * b * b;
            }
        } else
            for (int i = 0; i < t; i++)
                for (int j = 0; j < b; j++)
                    for (int side = 0; side < 2; side++) {
                        U value = forms[side]->v[W(end + i) * n + start + j];
                        for (int k = 0; k < j; k++) {
                            value = minus(value, mul(Y.v[W(i) * 2 * b + side * b + k],
                                                     L.v[W(start + j) * n + start + k]));
                            terms++;
                        }
                        Y.v[W(i) * 2 * b + side * b + j] = value;
                    }
        auto R = dense(C.v.data(), HC.v.data(), t, 2 * b, b);
        congruence_dense_terms += 2 * W(t) * b * b;
        products++;
        joined += 2 * W(t) * b;
        for (auto &h : H)
            std::vector<U>().swap(h.v);
        std::vector<U>().swap(HC.v);
        for (W i = 0; i < Y.v.size(); i++) {
            R[i] = mul(half, R[i]);
            Y.v[i] = minus(Y.v[i], R[i]);
            terms++;
        }
        for (int side = 0; side < 2; side++) {
            Matrix slice(t, b);
            for (int i = 0; i < t; i++)
                std::copy_n(Y.v.begin() + W(i) * 2 * b + side * b, b, slice.v.begin() + W(i) * b);
            if (symupdate_enabled)
                symmetric_update_tiled(*forms[side], end, slice, C);
            else {
                Matrix CT = transpose(C);
                auto V = dense(slice.v.data(), CT.v.data(), t, t, b);
                for (int i = 0; i < t; i++)
                    for (int j = 0; j <= i; j++)
                        forms[side]->v[W(end + i) * n + end + j] = minus(
                            forms[side]->v[W(end + i) * n + end + j], plus(V[W(i) * t + j], V[W(j) * t + i]));
            }
            congruence_dense_terms += W(t) * t * b;
        }
        for (W i = 0; i < Y.v.size(); i++)
            Y.v[i] = minus(Y.v[i], R[i]);
        std::vector<U>().swap(R);
        std::vector<U>().swap(C.v);
        cached_congruence_left_solve(L, end, Y, panel, cache);
        for (int i = 0; i < t; i++)
            for (int side = 0; side < 2; side++)
                std::copy_n(Y.v.begin() + W(i) * 2 * b + side * b, b,
                            forms[side]->v.begin() + W(end + i) * n + start);
    }
    for (auto f : forms)
        for (int i = 0; i < n; i++)
            for (int j = 0; j < i; j++)
                f->v[W(j) * n + i] = f->v[W(i) * n + j];
    congruence_scalar_terms += terms;
    congruence_calls += 2;
    pair_close_calls++;
    pair_close_products += products;
    pair_close_joined_entries += joined;
    return {std::move(A), std::move(B)};
}
static std::pair<Matrix, Matrix> cached_congruence_ldl_pair(const PrincipalSelection &pick, Matrix A,
                                                            Matrix B, int panel, bool verify) {
    Matrix original[2];
    if (verify) {
        original[0] = A;
        original[1] = B;
    }
    auto result = unit_lower_cached_congruence_pair(pick.triangle, std::move(A), std::move(B), panel);
    Matrix *forms[2] = {&result.first, &result.second};
    for (int side = 0; side < 2; side++) {
        auto &H = *forms[side];
        if (verify) {
            auto rebuilt = multiply(multiply(pick.triangle, H), transpose(pick.triangle));
            if (rebuilt.v != original[side].v)
                throw std::runtime_error("paired whole congruence reconstruction");
            congruence_checks++;
            congruence_checked_entries += H.v.size();
            std::vector<U>().swap(original[side].v);
        }
        for (int i = 0; i < H.r; i++)
            for (int j = 0; j < H.c; j++)
                H.v[W(i) * H.c + j] = mul(pick.inverse[i], H.v[W(i) * H.c + j]);
    }
    if (verify)
        pair_close_checks++;
    return result;
}
