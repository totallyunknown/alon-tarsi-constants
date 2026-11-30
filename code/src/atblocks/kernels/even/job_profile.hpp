// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Diagnostic-only job timers. They do not decide scheduling or arithmetic.
static std::atomic<W> profile_whole_ns[9]{}, profile_composed_ns[9]{}, profile_shared_ns[9]{};
static std::vector<double> profile_whole_jobs;
static void profile_build_whole(int id) {
    double begin = elapsed();
    build_whole(id);
    double seconds = elapsed() - begin;
    profile_whole_ns[nodes[whole_jobs[id].node].d] += W(seconds * 1e9);
    profile_whole_jobs[id] = seconds;
}
static void profile_build_composed(int id) {
    double begin = elapsed();
    build_composed(id);
    profile_composed_ns[nodes[compose_jobs[id].target].d] += W((elapsed() - begin) * 1e9);
}
static void profile_build_shared(int id) {
    double begin = elapsed();
    build_shared_factor(id);
    profile_shared_ns[nodes[compose_jobs[id].target].d] += W((elapsed() - begin) * 1e9);
}
static void profile_output(std::ostream &out) {
    out << ",\"preparation_profile\":[";
    for (int d = 1; d <= 8; d++) {
        if (d > 1)
            out << ',';
        out << "{\"depth\":" << d << ",\"whole_worker_seconds\":" << double(profile_whole_ns[d]) / 1e9
            << ",\"composed_worker_seconds\":" << double(profile_composed_ns[d]) / 1e9
            << ",\"shared_worker_seconds\":" << double(profile_shared_ns[d]) / 1e9 << '}';
    }
    out << "],\"factor_worker_seconds\":" << double(factor_wall_nanoseconds) / 1e9
        << ",\"folded_dense_terms\":" << folded_dense_terms
        << ",\"folded_scalar_updates\":" << folded_scalar_updates
        << ",\"factor_dense_terms\":" << factor_dense_terms
        << ",\"factor_row_updates\":" << factor_row_updates;
    std::vector<int> order(whole_jobs.size());
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.end(),
              [](int a, int b) { return profile_whole_jobs[a] > profile_whole_jobs[b]; });
    out << ",\"slowest_whole_jobs\":[";
    int count = 0;
    for (int id : order) {
        if (count == 20)
            break;
        if (count++)
            out << ',';
        const auto &node = nodes[whole_jobs[id].node];
        out << "{\"job\":" << id << ",\"nu\":" << node.nu << ",\"content\":";
        array(out, node.content);
        out << ",\"rank\":" << node.q << ",\"ambient\":" << node.D
            << ",\"seconds\":" << profile_whole_jobs[id] << '}';
    }
    out << ']';
}
