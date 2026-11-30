// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#include "stream_wino.hpp"
static int stream_wino_depth = 2, stream_wino_min = 8192, stream_wino_panel = 1024;
static bool stream_wino_verify = false;
static std::atomic<W> stream_wino_calls{0}, stream_wino_selected{0}, stream_wino_checks{0},
    stream_wino_checked_entries{0};
static std::atomic<W> stream_wino_nodes{0}, stream_wino_leaves{0}, stream_wino_terms{0},
    stream_wino_old_terms{0}, stream_wino_peak{0};
static void stream_wino_config() {
    auto value = [](const char *name, int def, int lo, int hi) {
        const char *raw = std::getenv(name);
        if (!raw)
            return def;
        std::string s = raw;
        size_t pos = 0;
        int n = std::stoi(s, &pos);
        if (pos != s.size() || n < lo || n > hi)
            throw std::runtime_error("stream Winograd option");
        return n;
    };
    stream_wino_depth = value("AT_JACKSON_STREAM_WINO", 2, 0, 2);
    stream_wino_min = value("AT_JACKSON_STREAM_WINO_MIN", 8192, 2, 1000000);
    stream_wino_panel = value("AT_JACKSON_STREAM_WINO_PANEL", 1024, 1, 4096);
    stream_wino_verify = value("AT_JACKSON_VERIFY_STREAM_WINO", 0, 0, 1);
    // Config variables have their static defaults/env settings at this point.
    int p = std::max({128, congruence_panel, end_panel});
    if (stream_wino_panel > 4 * p)
        throw std::runtime_error("stream Winograd phase reserve");
    if (stream_wino_verify && !verify_congruence)
        throw std::runtime_error("stream Winograd verification requires congruence verification reserve");
}
static Matrix stream_wino_final(Matrix left, const Matrix &right) {
    stream_wino_calls++;
    int q = left.r;
    if (!stream_wino_depth || q < stream_wino_min || P >= 65536)
        return multiply_left_inplace(std::move(left), right);
    if (left.r != left.c || right.r != right.c || q != right.r)
        throw std::runtime_error("stream Winograd final shape");
    int p = std::max({128, congruence_panel, end_panel});
    W bound = stream_wino_bound(q, stream_wino_depth, stream_wino_panel);
    if (bound > 8 * W(q) * q + 64 * W(p) * q + 512 * W(p) * p)
        throw std::runtime_error("stream Winograd numeric reservation");
    Matrix reference;
    if (stream_wino_verify)
        reference = left;
    StreamWinoStats stats;
    auto result =
        multiply_stream_winograd(std::move(left), right, stream_wino_depth, stats, stream_wino_panel);
    if (stats.live_temporary || stats.peak_temporary > bound)
        throw std::runtime_error("stream Winograd numeric workspace");
    if (stream_wino_verify) {
        auto expected = multiply_left_inplace(std::move(reference), right);
        if (expected.v != result.v)
            throw std::runtime_error("stream Winograd full final product");
        stream_wino_checks++;
        stream_wino_checked_entries += result.v.size();
    }
    stream_wino_selected++;
    stream_wino_nodes += stats.nodes;
    stream_wino_leaves += stats.leaves;
    stream_wino_terms += stats.leaf_terms;
    stream_wino_old_terms += W(q) * q * q;
    symupdate_peak(stream_wino_peak, stats.peak_temporary);
    return result;
}
static void stream_wino_output(std::ostream &out) {
    out << ",\"stream_wino_depth\":" << stream_wino_depth << ",\"stream_wino_min\":" << stream_wino_min
        << ",\"stream_wino_panel\":" << stream_wino_panel
        << ",\"stream_wino_verify\":" << (stream_wino_verify ? "true" : "false")
        << ",\"stream_wino_calls\":" << stream_wino_calls
        << ",\"stream_wino_selected\":" << stream_wino_selected
        << ",\"stream_wino_checks\":" << stream_wino_checks
        << ",\"stream_wino_checked_entries\":" << stream_wino_checked_entries
        << ",\"stream_wino_nodes\":" << stream_wino_nodes << ",\"stream_wino_leaves\":" << stream_wino_leaves
        << ",\"stream_wino_terms\":" << stream_wino_terms
        << ",\"stream_wino_old_terms\":" << stream_wino_old_terms
        << ",\"stream_wino_peak\":" << stream_wino_peak;
}
