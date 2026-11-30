// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// LDL-only selection and phase-specific work reservations.
// Exact blocked counterpart of the scalar principal-minor selector.
// Prefix solves and Schur products are dense; only a small panel is scalar.
static void
principal_blocked(PrincipalSelection &out, int D, int q,
                  const std::function<Matrix(const std::vector<int> &, const std::vector<int> &)> &query,
                  int panel, bool keep_gram = true) {
    if (q >= int(P) || panel < 1)
        throw std::runtime_error("blocked principal configuration");
    if (keep_gram)
        out.gram = Matrix(q, q);
    out.triangle = Matrix(q, q);
    std::vector<bool> used(D, false);
    if (!keep_gram) {
        out.selected.reserve(q);
        out.diagonal.reserve(q);
        out.inverse.reserve(q);
    }
    while (int(out.selected.size()) < q) {
        int before = out.selected.size();
        out.passes++;
        for (int begin = 0; begin < D && int(out.selected.size()) < q;) {
            check();
            int prefix = out.selected.size();
            std::vector<int> candidates;
            while (begin < D && int(candidates.size()) < std::min(panel, q - prefix)) {
                if (!used[begin])
                    candidates.push_back(begin);
                begin++;
            }
            int b = candidates.size();
            if (!b)
                continue;
            auto columns = out.selected;
            columns.insert(columns.end(), candidates.begin(), candidates.end());
            Matrix raw = query(candidates, columns);
            if (raw.r != b || raw.c != prefix + b)
                throw std::runtime_error("principal panel query shape");
            Matrix coeff(prefix, b);
            for (int i = 0; i < prefix; i++)
                for (int j = 0; j < b; j++)
                    coeff.v[W(i) * b + j] = raw.v[W(j) * raw.c + i];
            // coeff = diag^-1 L^-1 HP[S,B]; its transpose is the existing LDL prefix.
            for (int start = 0; start < prefix; start += 32) {
                int end = std::min(prefix, start + 32);
                for (int i = start; i < end; i++)
                    for (int k = start; k < i; k++) {
                        U f = out.triangle.v[W(i) * q + k];
                        if (f)
                            for (int j = 0; j < b; j++)
                                coeff.v[W(i) * b + j] =
                                    minus(coeff.v[W(i) * b + j], mul(f, coeff.v[W(k) * b + j]));
                    }
                for (int row = end; row < prefix; row += 128) {
                    int h = std::min(128, prefix - row);
                    Matrix A(h, end - start);
                    for (int i = 0; i < h; i++)
                        std::copy_n(out.triangle.v.begin() + W(row + i) * q + start, A.c,
                                    A.v.begin() + W(i) * A.c);
                    auto update = dense(A.v.data(), coeff.v.data() + W(start) * b, h, b, A.c);
                    for (W i = 0; i < update.size(); i++)
                        coeff.v[W(row) * b + i] = minus(coeff.v[W(row) * b + i], update[i]);
                }
            }
            for (int i = 0; i < prefix; i++)
                for (int j = 0; j < b; j++)
                    coeff.v[W(i) * b + j] = mul(coeff.v[W(i) * b + j], out.inverse[i]);
            Matrix schur(b, b);
            for (int i = 0; i < b; i++)
                for (int j = 0; j < b; j++)
                    schur.v[W(i) * b + j] = raw.v[W(i) * raw.c + prefix + j];
            if (prefix) {
                Matrix weighted = coeff;
                for (int i = 0; i < prefix; i++)
                    for (int j = 0; j < b; j++)
                        weighted.v[W(i) * b + j] = mul(weighted.v[W(i) * b + j], out.diagonal[i]);
                auto update = dense(coeff.v.data(), weighted.v.data(), b, b, prefix, true);
                for (W i = 0; i < update.size(); i++)
                    schur.v[i] = minus(schur.v[i], update[i]);
            }
            Matrix local(b, b);
            std::vector<int> accepted;
            for (int i = 0; i < b && int(out.selected.size()) < q; i++) {
                check();
                out.candidates++;
                U diagonal = schur.v[W(i) * b + i];
                if (!diagonal)
                    continue;
                int r = out.selected.size();
                U inverse = inv(diagonal);
                for (int j = 0; j < prefix; j++) {
                    U value = raw.v[W(i) * raw.c + j];
                    if (keep_gram)
                        out.gram.v[W(r) * q + j] = out.gram.v[W(j) * q + r] = value;
                    out.triangle.v[W(r) * q + j] = coeff.v[W(j) * b + i];
                }
                for (int j = 0; j < int(accepted.size()); j++) {
                    U value = raw.v[W(i) * raw.c + prefix + accepted[j]];
                    if (keep_gram)
                        out.gram.v[W(r) * q + prefix + j] = out.gram.v[W(prefix + j) * q + r] = value;
                    out.triangle.v[W(r) * q + prefix + j] = local.v[W(i) * b + j];
                }
                if (keep_gram)
                    out.gram.v[W(r) * q + r] = raw.v[W(i) * raw.c + prefix + i];
                out.triangle.v[W(r) * q + r] = 1;
                // Candidates already skipped stay skipped until the next complete pass.
                for (int j = i + 1; j < b; j++) {
                    U ell = mul(schur.v[W(j) * b + i], inverse);
                    local.v[W(j) * b + accepted.size()] = ell;
                    for (int k = i + 1; k < b; k++)
                        schur.v[W(j) * b + k] = minus(schur.v[W(j) * b + k], mul(ell, schur.v[W(i) * b + k]));
                }
                accepted.push_back(i);
                out.diagonal.push_back(diagonal);
                out.inverse.push_back(inverse);
                out.selected.push_back(candidates[i]);
                used[candidates[i]] = true;
            }
        }
        if (int(out.selected.size()) == before)
            throw std::runtime_error("no blocked principal pivot despite rank < prime");
    }
}
