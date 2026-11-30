// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Field-width-correct cache accounting for scalar and CRT4.
// Exact reusable inverses of diagonal blocks of X[pivots,:].
// Included after legacy_pivot_coordinates in the common row backend.
#include <atomic>
struct TriangularBlocks {
    std::vector<U> inverse;
    bool ready = false;
};
static bool triangular_enabled = true, triangular_verify = false, triangular_retired = false;
static int triangular_block = 32;
static std::vector<TriangularBlocks> triangular_cache;
static std::atomic<W> triangular_nodes{0}, triangular_blocks{0}, triangular_entries{0},
    triangular_capacity{0}, triangular_inverse_checks{0};
static std::atomic<W> triangular_calls{0}, triangular_outputs{0}, triangular_outer_terms{0},
    triangular_diagonal_terms{0}, triangular_checks{0}, triangular_checked_entries{0}, triangular_fallback{0};
static ATBLOCKS_LOCAL W tri_calls = 0, tri_outputs = 0, tri_outer = 0, tri_diagonal = 0, tri_checks = 0,
                        tri_checked = 0, tri_fallback = 0;
static double triangular_prepare_seconds = 0;
static W triangular_released_bytes = 0;
static void triangular_collect() {
    triangular_calls += tri_calls;
    triangular_outputs += tri_outputs;
    triangular_outer_terms += tri_outer;
    triangular_diagonal_terms += tri_diagonal;
    triangular_checks += tri_checks;
    triangular_checked_entries += tri_checked;
    triangular_fallback += tri_fallback;
    tri_calls = tri_outputs = tri_outer = tri_diagonal = tri_checks = tri_checked = tri_fallback = 0;
}
static void triangular_config() {
    if (const char *p = std::getenv("AT_JACKSON_TRIANGULAR_CACHE")) {
        std::string s = p;
        if (s != "0" && s != "1")
            throw std::runtime_error("triangular cache configuration");
        triangular_enabled = s == "1";
    }
    if (const char *p = std::getenv("AT_JACKSON_VERIFY_TRIANGULAR")) {
        std::string s = p;
        if (s != "0" && s != "1")
            throw std::runtime_error("triangular verification configuration");
        triangular_verify = s == "1";
    }
    if (const char *p = std::getenv("AT_JACKSON_TRIANGULAR_BLOCK")) {
        std::string s = p;
        if (s != "16" && s != "32" && s != "64" && s != "128" && s != "256")
            throw std::runtime_error("triangular block configuration");
        triangular_block = std::stoi(s);
    }
    if (triangular_verify && !triangular_enabled)
        throw std::runtime_error("triangular verification requires cache");
}
static void triangular_build(int id) {
    const auto &node = nodes.at(id);
    int q = node.q;
    if (q < 64)
        throw std::runtime_error("unexpected small triangular cache node");
    auto &cache = triangular_cache.at(id);
    if (cache.ready)
        throw std::runtime_error("duplicate triangular cache node");
    if (node.X.size() != W(node.D) * q || node.pivots.size() != size_t(q))
        throw std::runtime_error("triangular cache basis unavailable");
    W count = 0;
    for (int start = 0; start < q; start += triangular_block) {
        int b = std::min(triangular_block, q - start);
        count += W(b) * b;
    }
    cache.inverse.resize(count);
    W offset = 0;
    for (int start = 0; start < q; start += triangular_block) {
        check();
        int b = std::min(triangular_block, q - start);
        U *dst = cache.inverse.data() + offset;
        for (int i = 0; i < b; i++) {
            const U *row = node.X.data() + W(node.pivots[start + i]) * q + start;
            U inverse = mul(node.inorms[start + i], node.ambient_norms[node.pivots[start + i]]);
            if (mul(row[i], inverse) != 1)
                throw std::runtime_error("triangular diagonal inverse");
            for (int j = i + 1; j < b; j++)
                if (row[j])
                    throw std::runtime_error("canonical pivot matrix is not triangular");
            dst[W(i) * b + i] = inverse;
            for (int j = 0; j < i; j++) {
                U sum = 0;
                for (int k = j; k < i; k++)
                    sum = plus(sum, mul(row[k], dst[W(k) * b + j]));
                dst[W(i) * b + j] = minus(0, mul(inverse, sum));
            }
        }
        if (triangular_verify) {
            std::vector<U> original(W(b) * b);
            for (int i = 0; i < b; i++)
                std::copy_n(node.X.begin() + W(node.pivots[start + i]) * q + start, b,
                            original.begin() + W(i) * b);
            auto check_inverse = dense(original.data(), dst, b, b, b, false);
            for (int i = 0; i < b; i++)
                for (int j = 0; j < b; j++)
                    if (check_inverse[W(i) * b + j] != U(i == j))
                        throw std::runtime_error("triangular inverse product");
            triangular_inverse_checks++;
        }
        offset += W(b) * b;
        triangular_blocks++;
    }
    cache.ready = true;
    triangular_nodes++;
    triangular_entries += cache.inverse.size();
    triangular_capacity += sizeof(U) * cache.inverse.capacity();
}
static std::vector<U> pivot_coordinates(const Node &node, std::vector<U> selected, int columns) {
    if (!triangular_enabled || node.q < 64) {
        tri_fallback++;
        return legacy_pivot_coordinates(node, std::move(selected), columns);
    }
    if (triangular_retired)
        throw std::runtime_error("pivot solve after triangular cache retirement");
    size_t id = &node - nodes.data();
    if (id >= triangular_cache.size() || !triangular_cache[id].ready) {
        tri_fallback++;
        return legacy_pivot_coordinates(node, std::move(selected), columns);
    }
    if (columns < 0 || selected.size() != W(node.q) * columns)
        throw std::runtime_error("triangular cached solve shape");
    std::vector<U> reference;
    if (triangular_verify)
        reference = selected;
    const auto &cached = triangular_cache[id].inverse;
    W offset = 0;
    for (int start = 0; start < node.q; start += triangular_block) {
        check();
        int b = std::min(triangular_block, node.q - start);
        if (start) {
            std::vector<U> A(W(b) * start);
            for (int i = 0; i < b; i++)
                std::copy_n(node.X.begin() + W(node.pivots[start + i]) * node.q, start,
                            A.begin() + W(i) * start);
            auto product = dense(A.data(), selected.data(), b, columns, start, false);
            for (W i = 0; i < product.size(); i++)
                selected[W(start) * columns + i] = minus(selected[W(start) * columns + i], product[i]);
            tri_outer += W(b) * columns * start;
            left_updates += W(b) * columns * start;
        }
        auto solved =
            dense(cached.data() + offset, selected.data() + W(start) * columns, b, columns, b, false);
        std::copy(solved.begin(), solved.end(), selected.begin() + W(start) * columns);
        tri_diagonal += W(b) * b * columns;
        left_updates += W(b) * b * columns;
        offset += W(b) * b;
    }
    if (offset != cached.size())
        throw std::runtime_error("triangular inverse cache extent");
    if (triangular_verify) {
        reference = legacy_pivot_coordinates(node, std::move(reference), columns);
        if (reference != selected)
            throw std::runtime_error("cached versus scalar-panel pivot solve");
        tri_checks++;
        tri_checked += selected.size();
    }
    tri_calls++;
    tri_outputs += selected.size();
    return selected;
}
static void triangular_retire() {
    for (auto &c : triangular_cache) {
        triangular_released_bytes += sizeof(U) * c.inverse.capacity();
        std::vector<U>().swap(c.inverse);
        c.ready = false;
    }
    if (triangular_released_bytes != triangular_capacity.load())
        throw std::runtime_error("triangular cache release accounting");
    triangular_retired = true;
}
static void triangular_output(std::ostream &out) {
    triangular_collect();
    out << ",\"triangular_cache_enabled\":" << (triangular_enabled ? "true" : "false")
        << ",\"triangular_verify\":" << (triangular_verify ? "true" : "false")
        << ",\"triangular_block\":" << triangular_block << ",\"triangular_nodes\":" << triangular_nodes
        << ",\"triangular_blocks\":" << triangular_blocks << ",\"triangular_entries\":" << triangular_entries
        << ",\"triangular_capacity_bytes\":" << triangular_capacity
        << ",\"triangular_released_bytes\":" << triangular_released_bytes
        << ",\"triangular_inverse_checks\":" << triangular_inverse_checks
        << ",\"triangular_calls\":" << triangular_calls << ",\"triangular_outputs\":" << triangular_outputs
        << ",\"triangular_outer_terms\":" << triangular_outer_terms
        << ",\"triangular_diagonal_terms\":" << triangular_diagonal_terms
        << ",\"triangular_checks\":" << triangular_checks
        << ",\"triangular_checked_entries\":" << triangular_checked_entries
        << ",\"triangular_fallback_calls\":" << triangular_fallback
        << ",\"triangular_prepare_seconds\":" << triangular_prepare_seconds
        << ",\"triangular_retired\":" << (triangular_retired ? "true" : "false");
}
