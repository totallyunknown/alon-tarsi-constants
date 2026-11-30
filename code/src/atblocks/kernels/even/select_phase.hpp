// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Packed closing inputs retired after unpacking.
// Tiled exact symmetric updates.
// Named matrix payload only. Persistent arrays, GT maps, allocator/BLAS-private
// storage, stacks and container bookkeeping remain outside this reservation.
static bool phase_work_enabled = true;
static W phase_selection_retained = 0, phase_selection_peak = 0, phase_closing_peak = 0;
static W phase_selection_max = 0, phase_closing_max = 0, phase_old_max = 0;
static std::atomic<W> phase_gram_entries_avoided{0}, phase_selection_checks{0};
static void phase_work_config() {
    if (const char *s = std::getenv("AT_JACKSON_PHASE_WORK")) {
        std::string v = s;
        if (v != "0" && v != "1")
            throw std::runtime_error("phase work flag");
        phase_work_enabled = v == "1";
    }
    if (phase_work_enabled &&
        (!congruence_enabled || !lean_end || dump_forms || principal_panel_size < 1 ||
         verify_principal_panels || verify_projector_swaps || sparse_gram_mode || !receiver_enabled))
        throw std::runtime_error("phase work configuration");
}
static W phase_selection_weight(const EndType &t) {
    W q = nodes[t.left].q, D = nodes[t.left].D, r = 0;
    for (auto b : nodes[t.left].branches)
        for (int child : nodes[b.id].child_ids)
            r = std::max<W>(r, nodes[child].q);
    W p = std::max(128, principal_panel_size);
    // L only; the optional packed roundtrip temporarily unpacks a second L.
    // Query rectangles, their FP64 copies, Schur/solve panels and coordinates
    // fit in the remaining terms. Packed output itself is reserved separately.
    return select_inverse_extra(q) + (4 + (verify_coarse_cache ? 4 : 0)) * q * q + 32 * r * q + 64 * p * q +
           512 * p * p + 64 * D + 8388608;
}
static W phase_closing_weight(const EndType &t) {
    W q = nodes[t.left].q, p = std::max({128, congruence_panel, end_panel});
    // L,K,J:12q^2. Largest congruence update adds <=12q^2+32pq+4p^2.
    // Optional full reconstruction is covered by another 32q^2.
    // The final in-place GEMM needs <=16q^2+16pq instead.
    // Tiled update: 12q^2 plus panels; final in-place GEMM: 16q^2.
    // Full optional reconstruction still needs the old 56q^2 envelope.
    W tile = std::min<W>(q, symupdate_tile);
    // Unpacking needs 12q^2+12q, before any input is released. This is
    // below the net 13q^2 plus panel/linear envelope even without the credit.
    // Once inputs are freed, their 3q^2+9q bytes cover the 3q^2 credit.
    return ((verify_congruence ? 56 : (symupdate_enabled ? 16 : 24)) - (consume_end_enabled ? 3 : 0)) * q *
               q +
           64 * p * q + 512 * p * p + 64 * q + 8388608 + (symupdate_enabled ? 8 * tile * tile : 0);
}
static void phase_work_output(std::ostream &out) {
    out << ",\"phase_work_enabled\":" << (phase_work_enabled && global_enabled ? "true" : "false")
        << ",\"phase_selection_retained\":" << phase_selection_retained
        << ",\"phase_selection_peak\":" << phase_selection_peak
        << ",\"phase_closing_peak\":" << phase_closing_peak
        << ",\"phase_selection_max\":" << phase_selection_max
        << ",\"phase_closing_max\":" << phase_closing_max << ",\"phase_old_max\":" << phase_old_max
        << ",\"phase_gram_entries_avoided\":" << phase_gram_entries_avoided
        << ",\"phase_selection_checks\":" << phase_selection_checks;
}
