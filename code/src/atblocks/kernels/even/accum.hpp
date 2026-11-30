// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Constant-factor modular distribution into the lower triangle.
#include "axpy16.hpp"
static int accum_mode = 0;
static bool accum_oriented = false;
static std::atomic<W> accum_runs{0}, accum_run_entries{0}, accum_vector_entries{0},
    accum_irregular_entries{0}, accum_transpose_entries{0};
static void accum_config(bool live) {
    if (const char *p = std::getenv("AT_JACKSON_ACCUM_MODE"))
        accum_mode = std::stoi(p);
    if (const char *p = std::getenv("AT_JACKSON_ORIENTED_CACHE")) {
        std::string s = p;
        if (s != "0" && s != "1")
            throw std::runtime_error("oriented cache flag");
        accum_oriented = s == "1";
    }
    if (accum_mode < 0 || accum_mode > 2 || ((accum_mode || accum_oriented) && (!live || P > 65535)))
        throw std::runtime_error("contiguous accumulation configuration");
}
static void accum_output(std::ostream &out) {
    out << ",\"accum_mode\":" << accum_mode << ",\"accum_oriented\":" << (accum_oriented ? "true" : "false")
        << ",\"accum_backend\":\"" << at_axpy16::backend() << '"' << ",\"accum_runs\":" << accum_runs
        << ",\"accum_run_entries\":" << accum_run_entries
        << ",\"accum_vector_entries\":" << accum_vector_entries
        << ",\"accum_irregular_entries\":" << accum_irregular_entries
        << ",\"accum_transpose_entries\":" << accum_transpose_entries;
}
