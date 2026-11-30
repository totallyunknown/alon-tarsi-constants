// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Join independent row tiles of the trailing triangular update.
static bool wide_close_enabled = true;
static std::atomic<W> wide_close_solves{0}, wide_close_updates{0}, wide_close_old_updates{0},
    wide_close_terms{0}, wide_close_max_rows{0}, wide_close_scratch_peak{0};
static void wide_close_config() {
    if (const char *p = std::getenv("AT_JACKSON_WIDE_CLOSE")) {
        std::string s = p;
        if (s != "0" && s != "1")
            throw std::runtime_error("wide closing configuration");
        wide_close_enabled = s == "1";
    }
}
static void wide_close_peak(std::atomic<W> &peak, W value) {
    W old = peak.load();
    while (old < value && !peak.compare_exchange_weak(old, value)) {
    };
}
static void wide_close_output(std::ostream &out) {
    out << ",\"wide_close_enabled\":" << (wide_close_enabled ? "true" : "false")
        << ",\"wide_close_solves\":" << wide_close_solves << ",\"wide_close_updates\":" << wide_close_updates
        << ",\"wide_close_old_updates\":" << wide_close_old_updates
        << ",\"wide_close_terms\":" << wide_close_terms << ",\"wide_close_max_rows\":" << wide_close_max_rows
        << ",\"wide_close_scratch_peak\":" << wide_close_scratch_peak;
}
