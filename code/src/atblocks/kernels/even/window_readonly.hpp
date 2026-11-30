// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Thread-safe packing counters; maximum is per individual vector.
// Immutable end inputs. Arithmetic remains U; only stored residues pack.
static int packed_reads_requested =
    std::getenv("AT_JACKSON_PACKED_READS") ? std::stoi(std::getenv("AT_JACKSON_PACKED_READS")) : 1;
static int row_gather_mode =
    std::getenv("AT_JACKSON_ROW_GATHER") ? std::stoi(std::getenv("AT_JACKSON_ROW_GATHER")) : 2;
static bool packed_reads_ready = false;
static std::vector<std::vector<uint16_t>> packed_bases, packed_shared;
static std::map<std::pair<int, int>, std::vector<uint16_t>> packed_hodge;
static std::atomic<W> packed_basis_bytes{0}, packed_shared_bytes{0}, packed_hodge_bytes{0};
static std::atomic<W> packing_released_capacity{0}, packing_entries{0}, packing_extra_peak{0};
static double packing_seconds = 0;
struct EndReadView {
    int r, c;
    const U *wide = nullptr;
    const uint16_t *narrow = nullptr;
    U operator[](W index) const { return narrow ? U(narrow[index]) : wide[index]; }
};
static EndReadView end_basis_view(int id) {
    if (consume_input_phase)
        throw std::runtime_error("basis read after compact input phase");
    const Node &n = nodes[id];
    return {n.D, n.q, packed_reads_ready ? nullptr : n.X.data(),
            packed_reads_ready ? packed_bases[id].data() : nullptr};
}
static EndReadView end_shared_view(int original, int rid, int zid) {
    if (!consumed_end_targets.empty() && consumed_end_targets.at(zid))
        throw std::runtime_error("factor read after global window");
    if (original < 0) {
        int i = compose_ids.at({rid, zid, false});
        const Matrix &m = compose_jobs[i].shared;
        return {m.r, m.c, packed_reads_ready ? nullptr : m.v.data(),
                packed_reads_ready ? packed_shared[i].data() : nullptr};
    }
    auto key = std::make_pair(original, zid);
    const Matrix &m = hodge_shared.at(key);
    return {m.r, m.c, packed_reads_ready ? nullptr : m.v.data(),
            packed_reads_ready ? packed_hodge.at(key).data() : nullptr};
}
static void pack_end_vector(std::vector<U> &input, std::vector<uint16_t> &output) {
    static_assert(sizeof(uint16_t) == 2, "packed residue width");
    if (P > 65535)
        throw std::runtime_error("packed residue modulus");
    std::vector<uint16_t> result(input.size());
    for (W i = 0; i < input.size(); i++) {
        if (input[i] >= P)
            throw std::runtime_error("noncanonical packed residue");
        result[i] = uint16_t(input[i]);
    }
    W old_peak = packing_extra_peak.load(), extra = 2 * result.capacity();
    while (old_peak < extra && !packing_extra_peak.compare_exchange_weak(old_peak, extra)) {
    }
    packing_entries += input.size();
    packing_released_capacity += sizeof(U) * input.capacity();
    output = std::move(result);
    std::vector<U>().swap(input);
}
static void pack_end_inputs() {
    if (packed_reads_ready || !packed_reads_requested || P > 65535)
        return;
    double begin = elapsed();
    packed_bases.resize(nodes.size());
    packed_shared.resize(compose_jobs.size());
    for (size_t i = 0; i < nodes.size(); i++) {
        check();
        pack_end_vector(nodes[i].X, packed_bases[i]);
        packed_basis_bytes += 2 * packed_bases[i].capacity();
    }
    for (size_t i = 0; i < compose_jobs.size(); i++) {
        check();
        if (!packed_shared[i].empty()) {
            if (!compose_jobs[i].shared.v.empty())
                throw std::runtime_error("mixed packed shared factor");
            continue;
        }
        pack_end_vector(compose_jobs[i].shared.v, packed_shared[i]);
        packed_shared_bytes += 2 * packed_shared[i].capacity();
    }
    for (auto &item : hodge_shared) {
        check();
        auto &target = packed_hodge[item.first];
        if (!target.empty()) {
            if (!item.second.v.empty())
                throw std::runtime_error("mixed packed Hodge factor");
            continue;
        }
        pack_end_vector(item.second.v, target);
        packed_hodge_bytes += 2 * target.capacity();
    }
    packed_reads_ready = true;
    packing_seconds = elapsed() - begin;
}
// Copy one selected owner block. Source and destinations have distinct storage.
// Mode 0 retains column traversal; mode 1 changes traversal; mode 2 also fuses
// the diagonal weighting so Y need not be copied and traversed again.
template <class Input>
static void gather_end_block_impl(const Input *source, int source_cols,
                                  const std::vector<std::pair<int, int>> &selected, U scalar,
                                  const std::vector<U> &diagonal, Matrix &Y, Matrix *weighted, int start,
                                  int mode) {
    int count = selected.size();
    if (start < 0 || start + count > Y.c || int(diagonal.size()) != Y.r)
        throw std::runtime_error("end gather shape");
    if (mode == 0) {
        for (int j = 0; j < count; j++)
            for (int k = 0; k < Y.r; k++)
                Y.v[W(k) * Y.c + start + j] = mul(scalar, U(source[W(k) * source_cols + selected[j].second]));
        return;
    }
    for (int k = 0; k < Y.r; k++) {
        const Input *row = source + W(k) * source_cols;
        U *out = Y.v.data() + W(k) * Y.c + start;
        U *w = weighted ? weighted->v.data() + W(k) * Y.c + start : nullptr;
        if (scalar == 1) {
            for (int j = 0; j < count; j++) {
                U x = row[selected[j].second];
                out[j] = x;
                if (w)
                    w[j] = mul(diagonal[k], x);
            }
        } else {
            for (int j = 0; j < count; j++) {
                U x = mul(scalar, U(row[selected[j].second]));
                out[j] = x;
                if (w)
                    w[j] = mul(diagonal[k], x);
            }
        }
    }
}
static void gather_end_block(EndReadView source, const std::vector<std::pair<int, int>> &selected, U scalar,
                             const std::vector<U> &diagonal, Matrix &Y, Matrix *weighted, int start) {
    if (source.r != Y.r)
        throw std::runtime_error("end gather rank");
    if (source.narrow)
        gather_end_block_impl(source.narrow, source.c, selected, scalar, diagonal, Y, weighted, start,
                              row_gather_mode);
    else
        gather_end_block_impl(source.wide, source.c, selected, scalar, diagonal, Y, weighted, start,
                              row_gather_mode);
}
