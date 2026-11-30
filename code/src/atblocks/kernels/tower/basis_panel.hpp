// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Exact small panel factorization with canonical global-prefix validation.
#include <atomic>
static bool basis_panel_enabled = true, basis_panel_verify = false;
static ATBLOCKS_LOCAL W bp_panels = 0, bp_proposed = 0, bp_accepted = 0, bp_restarts = 0, bp_products = 0,
                        bp_checks = 0, bp_entries = 0;
static std::atomic<W> bp_total_panels{0}, bp_total_proposed{0}, bp_total_accepted{0}, bp_total_restarts{0},
    bp_total_products{0}, bp_total_checks{0}, bp_total_entries{0};
static void basis_panel_collect() {
    bp_total_panels += bp_panels;
    bp_total_proposed += bp_proposed;
    bp_total_accepted += bp_accepted;
    bp_total_restarts += bp_restarts;
    bp_total_products += bp_products;
    bp_total_checks += bp_checks;
    bp_total_entries += bp_entries;
    bp_panels = bp_proposed = bp_accepted = bp_restarts = bp_products = bp_checks = bp_entries = 0;
}
static void basis_panel_config() {
    if (const char *p = std::getenv("AT_JACKSON_BASIS_PANEL")) {
        std::string s = p;
        if (s != "0" && s != "1")
            throw std::runtime_error("basis panel configuration");
        basis_panel_enabled = s == "1";
    }
    if (const char *p = std::getenv("AT_JACKSON_VERIFY_BASIS_PANEL")) {
        std::string s = p;
        if (s != "0" && s != "1")
            throw std::runtime_error("basis panel verification configuration");
        basis_panel_verify = s == "1";
    }
    if (basis_panel_verify && !basis_panel_enabled)
        throw std::runtime_error("basis panel verification requires enabled panel");
}
static int basis_panel_accept(Node &n, std::vector<U> &diagonal, const std::vector<U> &Y,
                              const std::vector<int> &candidates, int &finished) {
    const int b = candidates.size();
    if (!b || Y.size() != W(n.D) * b)
        throw std::runtime_error("basis panel shape");
    std::vector<U> M(W(b) * b), T(W(b) * b), scales(W(b) * b), norms, inorms;
    std::vector<int> chosen;
    std::vector<bool> used(b, false);
    for (int i = 0; i < b; i++)
        std::copy_n(Y.begin() + W(candidates[i]) * b, b, M.begin() + W(i) * b);
    for (int k = 0; k < b; k++) {
        int j = 0;
        while (j < b && (used[j] || !M[W(j) * b + j]))
            j++;
        if (j == b)
            break;
        used[j] = true;
        chosen.push_back(j);
        U norm = mul(n.ambient_norms[candidates[j]], M[W(j) * b + j]), inorm = inv(norm);
        norms.push_back(norm);
        inorms.push_back(inorm);
        // Column k of T expresses the new residual column in the original panel.
        T[W(j) * b + k] = 1;
        for (int l = 0; l < k; l++) {
            U scale = scales[W(l) * b + j];
            if (scale)
                for (int i = 0; i < b; i++)
                    T[W(i) * b + k] = minus(T[W(i) * b + k], mul(scale, T[W(i) * b + l]));
        }
        for (int c = 0; c < b; c++)
            if (!used[c]) {
                U scale = mul(M[W(c) * b + j], mul(n.ambient_norms[candidates[c]], inorm));
                scales[W(k) * b + c] = scale;
                if (scale)
                    for (int i = 0; i < b; i++)
                        M[W(i) * b + c] = minus(M[W(i) * b + c], mul(scale, M[W(i) * b + j]));
            }
    }
    const int a = chosen.size();
    if (!a)
        throw std::runtime_error("empty basis panel proposal");
    std::vector<U> packed(W(b) * a);
    for (int i = 0; i < b; i++)
        std::copy_n(T.begin() + W(i) * b, a, packed.begin() + W(i) * a);
    auto V = dense(Y.data(), packed.data(), n.D, a, b, false);
    bp_panels++;
    bp_proposed += a;
    bp_products += W(n.D) * a * b;
    orthogonal_updates += W(n.D) * a * b;
    int accepted = 0;
    for (int k = 0; k < a && finished < n.q; k++) {
        int pivot = 0;
        while (pivot < n.D && !diagonal[pivot])
            pivot++;
        if (pivot == n.D)
            throw std::runtime_error("bad prime or projector rank");
        if (pivot != candidates[chosen[k]])
            break;
        if (V[W(pivot) * a + k] != diagonal[pivot])
            throw std::runtime_error("small basis panel pivot identity");
        n.norms.push_back(norms[k]);
        n.inorms.push_back(inorms[k]);
        n.pivots.push_back(pivot);
        for (int i = 0; i < n.D; i++) {
            U v = V[W(i) * a + k];
            n.X[W(i) * n.q + finished] = v;
            diagonal[i] = minus(diagonal[i], mul(mul(v, v), mul(n.ambient_norms[i], inorms[k])));
        }
        finished++;
        accepted++;
    }
    bp_accepted += accepted;
    if (accepted < a)
        bp_restarts++;
    if (!accepted)
        throw std::runtime_error("small basis panel made no progress");
    return accepted;
}
static void basis_panel_output(std::ostream &out) {
    basis_panel_collect();
    out << ",\"basis_panel_enabled\":" << (basis_panel_enabled ? "true" : "false")
        << ",\"basis_panel_verify\":" << (basis_panel_verify ? "true" : "false")
        << ",\"basis_panel_panels\":" << bp_total_panels << ",\"basis_panel_proposed\":" << bp_total_proposed
        << ",\"basis_panel_accepted\":" << bp_total_accepted
        << ",\"basis_panel_restarts\":" << bp_total_restarts
        << ",\"basis_panel_product_terms\":" << bp_total_products
        << ",\"basis_panel_checks\":" << bp_total_checks
        << ",\"basis_panel_checked_entries\":" << bp_total_entries;
}
