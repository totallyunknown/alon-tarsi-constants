// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#include "direct_form.hpp"
static bool direct_products_enabled = true;
static std::atomic<W> direct_product_rows{0}, direct_product_fallbacks{0}, direct_product_fallback_calls{0},
    direct_product_fallback_terms{0}, direct_product_calls{0}, direct_product_terms{0};
static std::atomic<W> direct_product_weighted{0}, direct_product_old_weighted{0}, direct_product_converted{0},
    direct_product_old_converted{0}, direct_product_outputs{0}, direct_product_peak{0};
static void direct_product_config() {
    if (const char *p = std::getenv("AT_JACKSON_DIRECT_PRODUCTS")) {
        std::string v = p;
        if (v != "0" && v != "1")
            throw std::runtime_error("direct products option");
        direct_products_enabled = v == "1";
    }
}
static void global_build_row(CoarseGroup &c, const std::vector<U> &diagonal, int a) {
    check();
    int r = diagonal.size();
    bool use = direct_products_enabled && direct_form_supported(r) && c.dims[a] > 0 && !c.right[a].empty();
    if (use)
        for (int start = 0; start < int(c.right[a].size());) {
            int width;
            start = coarse_chunk_end(c, a, r, start, width);
            if (W(r) * c.dims[a] * width < dense_threshold) {
                use = false;
                break;
            }
        }
    if (!use) {
        direct_product_fallbacks++;
        for (int start = 0; start < int(c.right[a].size());) {
            int width;
            start = coarse_chunk_end(c, a, r, start, width);
            direct_product_fallback_calls++;
            direct_product_fallback_terms += W(r) * c.dims[a] * width;
        }
        global_build_row_original(c, diagonal, a);
        return;
    }
    auto av = coarse_view(c.tokens[a], c.zid);
    DirectFormRow row(av, diagonal);
    for (int start = 0; start < int(c.right[a].size());) {
        int width;
        int end = coarse_chunk_end(c, a, r, start, width);
        std::vector<EndReadView> views;
        views.reserve(end - start);
        for (int k = start; k < end; k++)
            views.push_back(coarse_view(c.tokens[c.right[a][k]], c.zid));
        row.product(views, [&](size_t k, int i, int j, U value) {
            int b = c.right[a][start + k];
            c.narrow[c.offsets[W(a) * c.tokens.size() + b] + W(i) * c.dims[b] + j] = uint16_t(value);
        });
        start = end;
    }
    auto &s = row.stats;
    if (s.peak > global_row_weight(c, r, a))
        throw std::runtime_error("direct form old workspace reserve");
    direct_product_rows++;
    direct_product_calls += s.calls;
    direct_product_terms += s.terms;
    direct_product_weighted += s.weighted;
    direct_product_old_weighted += s.old_weighted;
    direct_product_converted += s.converted;
    direct_product_old_converted += s.old_converted;
    direct_product_outputs += s.outputs;
    symupdate_peak(direct_product_peak, s.peak);
    coarse_products += s.calls;
    coarse_product_terms += s.terms;
    blas_calls += s.calls;
    blas_terms += s.terms;
}
static void direct_product_output(std::ostream &out) {
    out << ",\"direct_products_enabled\":" << (direct_products_enabled ? "true" : "false")
        << ",\"direct_product_rows\":" << direct_product_rows
        << ",\"direct_product_fallbacks\":" << direct_product_fallbacks
        << ",\"direct_product_fallback_calls\":" << direct_product_fallback_calls
        << ",\"direct_product_fallback_terms\":" << direct_product_fallback_terms
        << ",\"direct_product_calls\":" << direct_product_calls
        << ",\"direct_product_terms\":" << direct_product_terms
        << ",\"direct_product_weighted\":" << direct_product_weighted
        << ",\"direct_product_old_weighted\":" << direct_product_old_weighted
        << ",\"direct_product_converted\":" << direct_product_converted
        << ",\"direct_product_old_converted\":" << direct_product_old_converted
        << ",\"direct_product_outputs\":" << direct_product_outputs
        << ",\"direct_product_peak\":" << direct_product_peak;
}
