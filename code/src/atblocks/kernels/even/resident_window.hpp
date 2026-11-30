// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Barrier-only numerical inventory. Global reservations include the packed
// input factors still needed by later windows, rather than only the outputs.
// The RSS guard remains separate: this is not a whole-process memory bound.
#ifdef __APPLE__
#include <malloc/malloc.h>
#include <mach/mach.h>
#elif defined(__GLIBC__)
#include <malloc.h>
#endif
static W resident_other_bytes = 0, resident_numerical_peak = 0;
static W resident_relief_calls = 0, resident_relief_reported_bytes = 0;
static double resident_relief_seconds = 0;
static std::vector<std::string> resident_relief_reports;
static W resident_current_rss() {
#ifdef __APPLE__
    mach_task_basic_info_data_t info{};
    mach_msg_type_number_t count = MACH_TASK_BASIC_INFO_COUNT;
    if (task_info(mach_task_self(), MACH_TASK_BASIC_INFO, reinterpret_cast<task_info_t>(&info), &count) !=
        KERN_SUCCESS)
        throw std::runtime_error("current RSS unavailable");
    return info.resident_size;
#else
    return 0;  // Not a current-RSS reading on other platforms.
#endif
}
static void resident_relief(const char *stage) {
    W before = resident_current_rss(), released = 0;
    double start = elapsed();
#ifdef __APPLE__
    released = malloc_zone_pressure_relief(nullptr, 0);
#elif defined(__GLIBC__)
    malloc_trim(0);  // Boolean result is deliberately not reported as byte count.
#endif
    double seconds = elapsed() - start;
    resident_relief_seconds += seconds;
    resident_relief_calls++;
    resident_relief_reported_bytes += released;
    std::ostringstream out;
    out << "{\"stage\":\"" << stage << "\",\"rss_before\":" << before
        << ",\"rss_after\":" << resident_current_rss() << ",\"reported_released_bytes\":" << released
        << ",\"seconds\":" << seconds << '}';
    resident_relief_reports.push_back(out.str());
}
static void resident_inventory_begin() {
    resident_other_bytes = compact_column_bytes + compact_pick_bytes;
    for (const auto &n : nodes)
        resident_other_bytes += sizeof(U) * (n.X.capacity() + n.norms.capacity() + n.inorms.capacity() +
                                             n.ambient_norms.capacity());
    for (const auto &r : rows)
        for (const auto &b : r.blocks)
            resident_other_bytes += sizeof(U) * b.A.capacity();
    for (const auto &w : whole_jobs)
        resident_other_bytes +=
            sizeof(U) * (w.value.v.capacity() + w.form.rows.v.capacity() + w.form.diagonal.capacity());
    for (const auto &c : compose_jobs)
        resident_other_bytes += sizeof(U) * (c.value.v.capacity() + c.shared.v.capacity());
    for (const auto &x : pairings)
        resident_other_bytes += sizeof(U) * x.second.v.capacity();
    for (const auto &x : lower_hodge)
        resident_other_bytes += sizeof(U) * x.second.v.capacity();
    for (const auto &x : hodge_shared)
        resident_other_bytes += sizeof(U) * x.second.v.capacity();
    for (const auto &x : selections)
        resident_other_bytes += sizeof(U) * x.second.E.v.capacity();
    resident_other_bytes += packed_basis_bytes.load();
}
static W resident_input_bytes() {
    return resident_other_bytes + packed_shared_bytes.load() + packed_hodge_bytes.load();
}
static W resident_window_free() {
    W inputs = resident_input_bytes();
    if (global_retained >= global_budget || inputs >= global_budget - global_retained)
        throw std::runtime_error("resident window input admission");
    return global_budget - global_retained - inputs;
}
static void resident_window_peak(W table, W work) {
    W total = resident_input_bytes() + global_retained + table + work;
    if (total > global_budget)
        throw std::runtime_error("resident window reservation overflow");
    resident_numerical_peak = std::max(resident_numerical_peak, total);
}
static void resident_output(std::ostream &out) {
    out << ",\"resident_other_bytes\":" << resident_other_bytes
        << ",\"resident_numerical_peak\":" << resident_numerical_peak
        << ",\"resident_relief_calls\":" << resident_relief_calls
        << ",\"resident_relief_reported_bytes\":" << resident_relief_reported_bytes
        << ",\"resident_relief_seconds\":" << resident_relief_seconds << ",\"resident_relief_reports\":[";
    for (size_t i = 0; i < resident_relief_reports.size(); i++) {
        if (i)
            out << ',';
        out << resident_relief_reports[i];
    }
    out << ']';
}
