// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Generated from the frozen selector; only its prefix solve changes.
// Same exact updates, all trailing rows in one dense call.
// Old selector retained only for direct validation; no production double work.
#define principal_blocked principal_blocked_reference
#include "principal.hpp"
#undef principal_blocked
static std::atomic<W> wide_principal_updates{0}, wide_principal_old_updates{0}, wide_principal_terms{0};
static std::atomic<W> wide_principal_checks{0}, wide_principal_checked_entries{0};
static bool wide_principal_verify = std::getenv("AT_JACKSON_WIDE_PRINCIPAL_VERIFY") &&
                                    std::string(std::getenv("AT_JACKSON_WIDE_PRINCIPAL_VERIFY")) == "1";
// LDL-only selection and phase-specific work reservations.
// Exact blocked counterpart of the scalar principal-minor selector.
// Prefix solves and Schur products are dense; only a small panel is scalar.
static void
principal_blocked_wide(PrincipalSelection &out, int D, int q,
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
                if (end < prefix) {
                    int row = end, h = prefix - end;
                    Matrix A(h, end - start);
                    wide_principal_updates++;
                    wide_principal_old_updates += (h + 127) / 128;
                    wide_principal_terms += W(h) * b * (end - start);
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

static void principal_blocked_prior(
    PrincipalSelection &out, int D, int q,
    const std::function<Matrix(const std::vector<int> &, const std::vector<int> &)> &query, int panel,
    bool keep_gram = true) {
    principal_blocked_wide(out, D, q, query, panel, keep_gram);
    if (wide_principal_verify) {
        PrincipalSelection ref;
        principal_blocked_reference(ref, D, q, query, panel, keep_gram);
        if (out.selected != ref.selected || out.gram.v != ref.gram.v || out.triangle.v != ref.triangle.v ||
            out.diagonal != ref.diagonal || out.inverse != ref.inverse || out.candidates != ref.candidates ||
            out.passes != ref.passes)
            throw std::runtime_error("wide versus tiled principal selection");
        wide_principal_checks++;
        wide_principal_checked_entries +=
            out.gram.v.size() + out.triangle.v.size() + out.diagonal.size() + out.inverse.size();
    }
}
static void wide_principal_output(std::ostream &out) {
    out << ",\"wide_principal_updates\":" << wide_principal_updates
        << ",\"wide_principal_old_updates\":" << wide_principal_old_updates
        << ",\"wide_principal_terms\":" << wide_principal_terms
        << ",\"wide_principal_checks\":" << wide_principal_checks
        << ",\"wide_principal_checked_entries\":" << wide_principal_checked_entries;
}

#include "select_inverse.hpp"
static void principal_blocked_cached(
    PrincipalSelection &out, int D, int q,
    const std::function<Matrix(const std::vector<int> &, const std::vector<int> &)> &query, int panel,
    bool keep_gram = true) {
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
    SelectInverseCache cache;
    while (int(out.selected.size()) < q) {
        int before = out.selected.size();
        out.passes++;
        for (int begin = 0; begin < D && int(out.selected.size()) < q;) {
            check();
            int prefix = out.selected.size();
            std::vector<int> candidates;
            while (begin < D && int(candidates.size()) < std::min(panel, q)) {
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
            cache.solve(out.triangle, prefix, coeff);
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

static void
principal_blocked(PrincipalSelection &out, int D, int q,
                  const std::function<Matrix(const std::vector<int> &, const std::vector<int> &)> &query,
                  int panel, bool keep_gram = true) {
    principal_blocked_cached(out, D, q, query, panel, keep_gram);
    if (select_inverse_verify) {
        PrincipalSelection reference;
        principal_blocked_prior(reference, D, q, query, panel, keep_gram);
        if (out.selected != reference.selected || out.gram.v != reference.gram.v ||
            out.triangle.v != reference.triangle.v || out.diagonal != reference.diagonal ||
            out.inverse != reference.inverse || out.candidates != reference.candidates ||
            out.passes != reference.passes)
            throw std::runtime_error("cached versus original prefix selection");
        select_inverse_selector_checks++;
        select_inverse_checked_entries +=
            out.gram.v.size() + out.triangle.v.size() + out.diagonal.size() + out.inverse.size();
    }
}
