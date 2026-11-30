// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Compute Hodge changes while all bases are canonical, consume each
// top shared factor once, and pack it in its existing row worker.
static int stream_hodge_requested =
    std::getenv("AT_JACKSON_STREAM_HODGE") ? std::stoi(std::getenv("AT_JACKSON_STREAM_HODGE")) : 1;
static bool stream_hodge_applied = false, stream_bases_ready = false;
static std::string stream_hodge_fallback;
static std::vector<int> stream_align_from, stream_align_for_compose, stream_self_for_compose;
static std::vector<Block *> stream_local_block;
static std::vector<U> stream_basis_scale;
static std::atomic<W> stream_alignment_terms{0}, stream_hodge_terms{0}, stream_shared_count{0},
    stream_hodge_count{0};
static std::atomic<W> stream_pack_ns{0}, stream_postprocess_ns{0};
static W stream_identity_terms_avoided = 0, stream_reverse_terms_avoided = 0, stream_hodge_entries = 0,
         stream_shared_expected = 0, stream_pairing_entries_released = 0;
static double stream_hodge_setup_seconds = 0, stream_finalize_seconds = 0, stream_basis_pack_seconds = 0;

static Matrix hodge_coordinates_direct(int left, int right, int n) {
    const auto &J = prepared_pairing(left, right, n);
    const Node &R = nodes[right];
    if (J.r != nodes[left].q || J.c != R.q)
        throw std::runtime_error("direct Hodge shape");
    Matrix Q(J.c, J.r);
    for (int i = 0; i < Q.r; i++)
        for (int j = 0; j < Q.c; j++)
            Q.v[W(i) * Q.c + j] = mul(J.v[W(j) * J.c + i], R.inorms[i]);
    stream_identity_terms_avoided += W(Q.r) * Q.c * Q.c;
    stream_hodge_entries += Q.v.size();
    return Q;
}
static void stream_pack(std::vector<U> &input, std::vector<uint16_t> &output) {
    double begin = elapsed();
    pack_end_vector(input, output);
    stream_pack_ns += W((elapsed() - begin) * 1e9);
}
static void begin_stream_hodge(const std::vector<EndType> &types, int n, bool compare_upper,
                               size_t expected) {
    if (!stream_hodge_requested)
        stream_hodge_fallback = "disabled";
    else if (!packed_reads_requested)
        stream_hodge_fallback = "packing disabled";
    else if (P > 65535)
        stream_hodge_fallback = "wide field";
    else if (!align_lower)
        stream_hodge_fallback = "unaligned basis";
    else if (compare_upper)
        stream_hodge_fallback = "full upper control";
    else if (!stream_top_rows)
        stream_hodge_fallback = "row streaming disabled";
    else
        stream_hodge_applied = true;
    if (!stream_hodge_applied)
        return;
    double begin = elapsed();
    std::set<int> family;
    for (const auto &t : types)
        for (auto b : nodes[t.left].branches)
            family.insert(b.id);
    stream_align_from.assign(nodes.size(), -1);
    stream_basis_scale.resize(nodes.size());
    stream_self_for_compose.assign(compose_jobs.size(), -1);
    stream_align_for_compose.assign(compose_jobs.size(), -1);
    stream_shared_expected = expected;
    stream_local_block.assign(compose_jobs.size(), nullptr);
    packed_bases.resize(nodes.size());
    packed_shared.resize(compose_jobs.size());
    // Only one direction per nonself pair is ever used after alignment.
    // Q=N_right^-1 J^T: multiplying by an identity matrix is unnecessary.
    for (int id : family) {
        int other = node_id(complement(nodes[id].nu, nodes[id].d, n), nodes[id].content);
        if (!family.count(other))
            throw std::runtime_error("incomplete streamed Hodge family");
        int source_row = row_ids.at({id, (1 << nodes[id].d) - 1});
        for (auto &b : rows[source_row].blocks)
            stream_local_block[compose_ids.at({source_row, b.target, false})] = &b;
        if (other != id && !shape_less(nodes[id].nu, nodes[other].nu)) {
            stream_reverse_terms_avoided += W(nodes[id].q) * nodes[id].q * nodes[id].q;
            continue;
        }
        lower_hodge[id] = hodge_coordinates_direct(id, other, n);
        if (other != id) {
            U scale = similitude_basis(id, other, n);
            stream_align_from[other] = id;
            stream_basis_scale[other] = scale;
            hodge_scalar[id] = 1;
            hodge_scalar[other] = scale;
            alignment_pairs++;
            int rid = row_ids.at({other, (1 << nodes[other].d) - 1});
            for (const auto &b : rows[rid].blocks)
                stream_align_for_compose[compose_ids.at({rid, b.target, false})] = id;
        } else {
            int rid = row_ids.at({id, (1 << nodes[id].d) - 1});
            for (const auto &b : rows[rid].blocks) {
                int cid = compose_ids.at({rid, b.target, false});
                stream_self_for_compose[cid] = id;
                const auto &F = whole_jobs.at(whole_ids.at({b.target, false})).form;
                // Precreate metadata/map entries: workers only modify distinct values.
                Matrix shape;
                shape.r = F.rows.r;
                shape.c = nodes[id].q;
                hodge_shared.emplace(std::make_pair(id, b.target), std::move(shape));
                packed_hodge.emplace(std::make_pair(id, b.target), std::vector<uint16_t>{});
            }
        }
    }
    // These scales can request the reverse pairings, but never a reverse Q.
    for (const auto &t : types)
        upper_scale[t.left] = similitude_ambient(t.left, t.dl, n);
    pairings_frozen = true;
    // The remaining preparation consumes stored row blocks and whole factors.
    // No pairing query is valid after canonical bases start changing.
    for (const auto &item : pairings)
        stream_pairing_entries_released += item.second.v.size();
    pairings.clear();
    stream_hodge_setup_seconds = elapsed() - begin;
}
static void finish_stream_shared(int cid) {
    if (!stream_hodge_applied)
        return;
    double begin = elapsed();
    auto &c = compose_jobs[cid];
    int source = rows[c.row].source;
    if (!c.shared_ready)
        throw std::runtime_error("stream shared not prepared");
    int left = stream_align_for_compose[cid];
    if (left >= 0) {
        if (c.shared.r)
            c.shared = multiply(c.shared, lower_hodge.at(left));
        stream_alignment_terms += W(c.shared.r) * nodes[source].q * nodes[source].q;
    }
    int self = stream_self_for_compose[cid];
    if (self >= 0) {
        const auto key = std::make_pair(self, c.target);
        auto &image = hodge_shared.at(key);
        if (c.shared.r)
            image = multiply(c.shared, lower_hodge.at(self));
        stream_hodge_terms += W(image.r) * image.c * image.c;
        stream_pack(image.v, packed_hodge.at(key));
        packed_hodge_bytes += 2 * packed_hodge.at(key).capacity();
        stream_hodge_count++;
    }
    stream_pack(c.shared.v, packed_shared[cid]);
    packed_shared_bytes += 2 * packed_shared[cid].capacity();
    stream_shared_count++;
    // The only remaining consumer of this numerical block was the just-built
    // shared factor. Keep its metadata, release its input before the next block.
    if (Block *input = stream_local_block[cid]) {
        streamed_local_entries += input->A.size();
        std::vector<U>().swap(input->A);
    }
    stream_postprocess_ns += W((elapsed() - begin) * 1e9);
}
static void pack_stream_bases(int n, int threads) {
    if (!stream_hodge_applied || stream_bases_ready)
        throw std::runtime_error("stream basis state");
    double begin = elapsed();
    std::vector<int> jobs;
    for (int id = 0; id < int(nodes.size()); id++)
        if (full_basis[id])
            jobs.push_back(id);
    std::sort(jobs.begin(), jobs.end(), [](int a, int b) { return nodes[a].X.size() > nodes[b].X.size(); });
    // All whole operators and symmetric factors have finished. Shared factors
    // use only stored local rows, F.rows and unchanged dimensions. A canonical
    // basis is no longer consumed by preparation; pairings/scales are fixed.
    // Different pairs have disjoint right nodes; left norms stay canonical.
    tower_jobs(jobs, threads, [](int id) {
        Node &R = nodes[id];
        int left = stream_align_from[id];
        if (left >= 0) {
            const Node &L = nodes[left];
            const Matrix &Q = lower_hodge.at(left);
            R.X = dense(R.X.data(), Q.v.data(), R.D, R.q, R.q);
            stream_alignment_terms += W(R.D) * R.q * R.q;
            R.norms.resize(R.q);
            R.inorms.resize(R.q);
            for (int i = 0; i < R.q; i++) {
                R.norms[i] = mul(stream_basis_scale[id], L.norms[i]);
                R.inorms[i] = inv(R.norms[i]);
            }
            R.pivots.clear();
        }
        stream_pack(R.X, packed_bases[id]);
        packed_basis_bytes += 2 * packed_bases[id].capacity();
    });
    // Rebuild upper ambient norms only after every lower norm is final.
    for (int id = 0; id < int(nodes.size()); id++)
        if (nodes[id].d == n / 2 && !full_basis[id]) {
            auto &node = nodes[id];
            node.D = 0;
            node.branches.clear();
            node.where.clear();
            node.ambient_norms.clear();
            build_layout(id);
        }
    stream_bases_ready = true;
    stream_basis_pack_seconds = elapsed() - begin;
}
static void finish_stream_hodge() {
    if (!stream_hodge_applied || !stream_bases_ready)
        throw std::runtime_error("stream Hodge finalization state");
    double begin = elapsed();
    alignment_terms += stream_alignment_terms.load();
    hodge_terms += stream_hodge_terms.load();
    for (auto kv : hodge_scalar)
        lower_hodge.erase(kv.first);
    if (stream_hodge_count != hodge_shared.size() || stream_shared_count != stream_shared_expected)
        throw std::runtime_error("stream Hodge image coverage");
    // Every end input now uses the same narrow representation as.
    packed_reads_ready = true;
    stream_finalize_seconds = elapsed() - begin;
}
