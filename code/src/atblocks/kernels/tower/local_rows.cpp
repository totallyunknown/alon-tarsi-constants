// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Cached exact canonical pivot solves in the odd tower.
// Bounded direct local rows in recursive invariant coordinates. The shared
// basis kernel uses 31-bit residues. No full GT weight vectors are constructed.
#include "recursive_basis.cpp"
#ifdef ATROWS_BLAS
#ifdef __APPLE__
#include <Accelerate/Accelerate.h>
#else
#include <cblas.h>
#endif
#endif
using Vec = std::unordered_map<Shape, U>;
static ATBLOCKS_LOCAL W gate_entries = 0, gate_peak = 0, gate_updates = 0, local_entries = 0,
                        gate_requests = 0, gate_cache_hits = 0, gate_live_peak = 0;
static bool transient_gates = false;
static ATBLOCKS_LOCAL W right_updates = 0, left_updates = 0, scalar_updates = 0, peak_intermediate = 0;
static ATBLOCKS_LOCAL W blas_calls = 0, blas_terms = 0;
static W dense_threshold = 10000;
static std::vector<U> dense(const U *A, const U *B, int m, int n, int k, bool transA = false) {
    check();
    std::vector<U> result((W)m * n);
#ifdef ATROWS_BLAS
    if ((W)m * n * k >= dense_threshold) {
        // A smaller CRT field needs only one exact Binary64 product whenever every
        // nonnegative partial dot sum is <2^53. Use division to avoid bound overflow.
        W square = W(P - 1) * (P - 1);
        if (W(k) <= ((W(1) << 53) - 1) / square) {
            if (W(m) * k + W(k) * n + W(m) * n > entry_limit)
                throw std::runtime_error("BLAS workspace budget");
            std::vector<double> a(W(m) * k), b(W(k) * n), c(W(m) * n);
            for (W i = 0; i < a.size(); i++)
                a[i] = A[i];
            for (W i = 0; i < b.size(); i++)
                b[i] = B[i];
            cblas_dgemm(CblasRowMajor, transA ? CblasTrans : CblasNoTrans, CblasNoTrans, m, n, k, 1, a.data(),
                        transA ? m : k, b.data(), n, 0, c.data(), n);
            check();
            for (W i = 0; i < c.size(); i++) {
                W value = c[i];
                if (double(value) != c[i])
                    throw std::runtime_error("BLAS noninteger narrow result");
                result[i] = value % P;
            }
            blas_calls++;
            blas_terms += W(m) * n * k;
            return result;
        }
        // Each nonnegative product and every partial dot sum is an integer <2^53.
        const W max_digit_sum = 98302;
        if ((W)k * max_digit_sum * max_digit_sum >= (W(1) << 53))
            throw std::runtime_error("BLAS exactness bound");
        if ((W)m * k + (W)k * n + (W)m * n > entry_limit)
            throw std::runtime_error("BLAS workspace budget");
        std::vector<double> al((W)m * k), ah(al.size()), as(al.size()), bl((W)k * n), bh(bl.size()),
            bs(bl.size());
        for (W i = 0; i < al.size(); i++) {
            al[i] = A[i] & 65535;
            ah[i] = A[i] >> 16;
            as[i] = al[i] + ah[i];
        }
        for (W i = 0; i < bl.size(); i++) {
            bl[i] = B[i] & 65535;
            bh[i] = B[i] >> 16;
            bs[i] = bl[i] + bh[i];
        }
        std::vector<double> ll((W)m * n), hh(ll.size()), ss(ll.size());
        auto ta = transA ? CblasTrans : CblasNoTrans;
        int lda = transA ? m : k;
        cblas_dgemm(CblasRowMajor, ta, CblasNoTrans, m, n, k, 1, al.data(), lda, bl.data(), n, 0, ll.data(),
                    n);
        check();
        cblas_dgemm(CblasRowMajor, ta, CblasNoTrans, m, n, k, 1, ah.data(), lda, bh.data(), n, 0, hh.data(),
                    n);
        check();
        cblas_dgemm(CblasRowMajor, ta, CblasNoTrans, m, n, k, 1, as.data(), lda, bs.data(), n, 0, ss.data(),
                    n);
        check();
        U radix = 65536, radix2 = mul(radix, radix);
        for (W i = 0; i < ll.size(); i++) {
            W l = ll[i], h = hh[i], s = ss[i];
            if (double(l) != ll[i] || double(h) != hh[i] || double(s) != ss[i] || s < l + h)
                throw std::runtime_error("BLAS noninteger result");
            result[i] = plus(l % P, plus(mul((s - l - h) % P, radix), mul(h % P, radix2)));
        }
        blas_calls++;
        blas_terms += (W)m * n * k;
        return result;
    }
#endif
    for (int i = 0; i < m; i++) {
        check();
        for (int h = 0; h < k; h++) {
            U a = A[transA ? (W)h * m + i : (W)i * k + h];
            if (a)
                for (int j = 0; j < n; j++)
                    result[(W)i * n + j] = plus(result[(W)i * n + j], mul(a, B[(W)h * n + j]));
        }
    }
    return result;
}
static int weight(Shape x) {
    int s = 0;
    for (int i = 0; i < 8; i++)
        s += part(x, i);
    return s;
}
static void bound_vector(const Vec &v) {
    gate_peak = std::max<W>(gate_peak, v.size());
    if (v.size() > entry_limit)
        throw std::runtime_error("gate state budget");
}
static Vec act(const Vec &v, Shape nu, Shape zeta, int d, int direction) {
    Vec answer;
    for (auto x : v)
        for (auto edge : middle(nu, zeta, x.first, d + 1, direction)) {
            add(answer, edge.first, mul(x.second, edge.second));
            gate_updates++;
        }
    bound_vector(answer);
    return answer;
}
static ATBLOCKS_LOCAL std::map<std::tuple<Shape, Shape, Shape, int, int>, std::vector<Pair>> gates;
static const std::vector<Pair> &legacy_gate(Shape nu, Shape eta, Shape zeta, int d, int delta) {
    gate_requests++;
    auto key = std::make_tuple(nu, eta, zeta, d, delta);
    if (!transient_gates) {
        auto found = gates.find(key);
        if (found != gates.end()) {
            gate_cache_hits++;
            return found->second;
        }
    }
    check();
    int a = weight(eta) - weight(zeta), b = weight(nu) - weight(eta);
    if (a < 0 || b < delta)
        throw std::runtime_error("gate weights");
    Vec current{{eta, 1}};
    if (delta)
        current = act(current, nu, zeta, d, 1);
    a += delta;
    b -= delta;
    int h = std::abs(a - b), limit = std::min(a, b), up = a >= b ? 1 : -1;
    U factor = mul((limit & 1) ? P - 1 : 1, ifact[h]);
    Vec answer;
    for (auto x : current)
        add(answer, x.first, mul(x.second, factor));
    for (int k = 1; k <= limit; k++) {
        check();
        Vec next = act(act(current, nu, zeta, d, up), nu, zeta, d, -up);
        for (auto x : current)
            add(next, x.first, mul(x.second, number(-(k - 1) * (h + k))));
        current = std::move(next);
        if (current.empty())
            break;
        factor = minus(0, mul(factor, mul(small_inv[k], small_inv[k + h])));
        for (auto x : current)
            add(answer, x.first, mul(x.second, factor));
        bound_vector(answer);
    }
    for (int k = 0; k < h; k++) {
        check();
        answer = act(answer, nu, zeta, d, -up);
    }
    W live = (transient_gates ? 0 : gate_entries) + answer.size();
    if (live > entry_limit)
        throw std::runtime_error("gate cache budget");
    gate_live_peak = std::max(gate_live_peak, live);
    gate_entries += answer.size();
    if (transient_gates) {
        static ATBLOCKS_LOCAL std::vector<Pair> scratch;
        scratch = ordered(answer);
        return scratch;
    }
    return gates.emplace(key, ordered(answer)).first->second;
}
#include "gate.hpp"
static ATBLOCKS_LOCAL std::map<std::pair<Shape, int>, U> scales;
static U top_scale(Shape nu, int d) {
    auto key = std::make_pair(nu, d);
    auto it = scales.find(key);
    if (it != scales.end())
        return it->second;
    U den = 1;
    for (int t = 0; t < d; t++)
        den = mul(den, fact[part(nu, t)]);
    for (int i = 1; i < d; i++)
        for (int t = 0; t < i; t++)
            den = mul(den, part(nu, t) + i - t);
    return scales.emplace(key, inv(den)).first->second;
}
static U embedding_ratio(Shape nu, Shape eta, int d) {
    U ratio = mul(top_scale(nu, d), inv(top_scale(eta, d - 1)));
    for (int t = 0; t < d - 1; t++)
        ratio = mul(ratio, part(eta, t) + d - 1 - t);
    return ratio;
}
struct Block {
    int target;
    std::vector<U> A;
};
struct Row {
    int source, mask;
    std::vector<int> targets;
    std::unordered_map<Shape, int> where;
    std::vector<Block> blocks;
    double seconds = 0;
};
static std::vector<Row> rows;
static std::map<std::pair<int, int>, int> row_ids;
static void local_gram(int rid) {
    check();
    Row &r = rows[rid];
    Node &src = nodes[r.source];
    double begin = elapsed();
    if (src.d == 1) {
        if (r.targets.size() != 1)
            throw std::runtime_error("scalar targets");
        r.blocks.push_back({r.targets[0], {1}});
        local_entries++;
        return;
    }
    // A nonzero selected output must branch through this lower partition.
    // Shared lower rows can contain targets needed only by other upper jobs.
    std::unordered_map<Shape, bool> wanted_lower;
    for (int target : r.targets)
        for (const auto &branch : nodes[target].branches)
            wanted_lower[nodes[branch.id].nu] = true;
    std::map<int, std::vector<U>> Z;
    W live = 0;
    for (auto sb : src.branches) {
        Node &eta = nodes[sb.id];
        U ratio = embedding_ratio(src.nu, eta.nu, src.d);
        auto li = row_ids.find({sb.id, r.mask & ((1 << (src.d - 1)) - 1)});
        if (li == row_ids.end())
            continue;
        int lower_id = li->second;
        if (lower_id >= rid)
            throw std::runtime_error("row plan order");
        for (const auto &lower : rows[lower_id].blocks) {
            check();
            Node &zeta = nodes[lower.target];
            if (!wanted_lower.count(zeta.nu))
                continue;
            const auto &all = gate(src.nu, eta.nu, zeta.nu, src.d, (r.mask >> (src.d - 1)) & 1);
            std::vector<std::pair<int, U>> choices;
            for (auto g : all) {
                auto it = r.where.find(g.first);
                if (it != r.where.end())
                    choices.emplace_back(it->second, g.second);
            }
            if (choices.empty())
                continue;
            auto Y = dense(lower.A.data(), src.X.data() + (W)sb.off * src.q, zeta.q, src.q, eta.q);
            bool nonzero = false;
            right_updates += (W)zeta.q * src.q * eta.q;
            for (U v : Y)
                nonzero |= v != 0;
            if (!nonzero)
                continue;
            for (auto choice : choices) {
                Node &out = nodes[choice.first];
                auto it = Z.find(choice.first);
                if (it == Z.end()) {
                    W size = (W)out.D * src.q;
                    if (live + size > entry_limit)
                        throw std::runtime_error("local intermediate budget");
                    live += size;
                    it = Z.emplace(choice.first, std::vector<U>(size)).first;
                    peak_intermediate = std::max(peak_intermediate, live);
                }
                auto ci = out.where.find(zeta.nu);
                if (ci == out.where.end())
                    throw std::runtime_error("missing target child");
                auto br = out.branches[ci->second];
                U factor = mul(ratio, choice.second);
                auto &acc = it->second;
                for (int i = 0; i < zeta.q; i++)
                    for (int j = 0; j < src.q; j++) {
                        W pos = (W)(br.off + i) * src.q + j;
                        acc[pos] = plus(acc[pos], mul(factor, Y[(W)i * src.q + j]));
                        scalar_updates++;
                    }
            }
        }
    }
    for (auto &entry : Z) {
        check();
        Node &out = nodes[entry.first];
        W size = (W)out.q * src.q;
        if (local_entries + size > entry_limit)
            throw std::runtime_error("local matrix budget");
        auto &z = entry.second;
        for (auto tb : out.branches) {
            Node &child = nodes[tb.id];
            for (int h = 0; h < child.q; h++) {
                check();
                U f = mul(tb.factor, child.norms[h]);
                int off = tb.off + h;
                for (int j = 0; j < src.q; j++)
                    z[(W)off * src.q + j] = mul(f, z[(W)off * src.q + j]);
            }
        }
        auto matrix = dense(out.X.data(), z.data(), out.q, src.q, out.D, true);
        left_updates += (W)out.q * src.q * out.D;
        bool nonzero = false;
        for (int i = 0; i < out.q; i++)
            for (int j = 0; j < src.q; j++) {
                W pos = (W)i * src.q + j;
                matrix[pos] = mul(matrix[pos], out.inorms[i]);
                nonzero |= matrix[pos] != 0;
            }
        if (nonzero) {
            local_entries += size;
            r.blocks.push_back({entry.first, std::move(matrix)});
        }
    }
    r.seconds = elapsed() - begin;
}
static bool local_pivot_mode = true, verify_local_pivots = false;
static ATBLOCKS_LOCAL W compared_local_entries = 0;
static std::vector<U> legacy_pivot_coordinates(const Node &node, std::vector<U> selected, int columns) {
    // X[pivots,:] is lower triangular. Its diagonal is norm / ambient_norm.
    const int tile = 32;
    for (int start = 0; start < node.q; start += tile) {
        check();
        int b = std::min(tile, node.q - start);
        if (start) {
            std::vector<U> A(W(b) * start);
            for (int i = 0; i < b; i++)
                std::copy_n(node.X.begin() + W(node.pivots[start + i]) * node.q, start,
                            A.begin() + W(i) * start);
            auto prod = dense(A.data(), selected.data(), b, columns, start);
            left_updates += W(b) * columns * start;
            for (W i = 0; i < prod.size(); i++)
                selected[W(start) * columns + i] = minus(selected[W(start) * columns + i], prod[i]);
        }
        for (int i = start; i < start + b; i++) {
            for (int j = start; j < i; j++) {
                U c = node.X[W(node.pivots[i]) * node.q + j];
                if (!c)
                    continue;
                for (int k = 0; k < columns; k++)
                    selected[W(i) * columns + k] =
                        minus(selected[W(i) * columns + k], mul(c, selected[W(j) * columns + k]));
                left_updates += columns;
            }
            U inverse = mul(node.inorms[i], node.ambient_norms[node.pivots[i]]);
            for (int k = 0; k < columns; k++)
                selected[W(i) * columns + k] = mul(selected[W(i) * columns + k], inverse);
        }
    }
    return selected;
}
#include "triangular.hpp"
static void local_selected(int rid) {
    check();
    Row &r = rows[rid];
    Node &src = nodes[r.source];
    double begin = elapsed();
    if (src.d == 1) {
        local_gram(rid);
        return;
    }
    using Selection = std::unordered_map<Shape, std::vector<std::pair<int, int>>>;
    std::map<int, Selection> picks;
    std::unordered_map<Shape, bool> wanted;
    for (int tid : r.targets) {
        const Node &out = nodes[tid];
        auto &selection = picks[tid];
        for (int i = 0; i < out.q; i++) {
            int pivot = out.pivots[i];
            bool found = false;
            for (auto br : out.branches)
                if (br.off <= pivot && pivot < br.off + nodes[br.id].q) {
                    selection[nodes[br.id].nu].push_back({i, pivot - br.off});
                    wanted[nodes[br.id].nu] = true;
                    found = true;
                    break;
                }
            if (!found)
                throw std::runtime_error("unresolved target pivot");
        }
    }
    std::map<int, std::vector<U>> Z;
    W live = 0;
    for (auto sb : src.branches) {
        Node &eta = nodes[sb.id];
        U ratio = embedding_ratio(src.nu, eta.nu, src.d);
        auto li = row_ids.find({sb.id, r.mask & ((1 << (src.d - 1)) - 1)});
        if (li == row_ids.end())
            continue;
        for (const auto &lower : rows[li->second].blocks) {
            check();
            const Node &zeta = nodes[lower.target];
            if (!wanted.count(zeta.nu))
                continue;
            std::vector<std::pair<int, U>> choices;
            for (auto g : gate(src.nu, eta.nu, zeta.nu, src.d, 1)) {
                auto it = r.where.find(g.first);
                if (it != r.where.end() && picks.at(it->second).count(zeta.nu))
                    choices.push_back({it->second, g.second});
            }
            if (choices.empty())
                continue;
            auto Y = dense(lower.A.data(), src.X.data() + W(sb.off) * src.q, zeta.q, src.q, eta.q);
            right_updates += W(zeta.q) * src.q * eta.q;
            for (auto choice : choices) {
                const Node &target = nodes[choice.first];
                auto it = Z.find(choice.first);
                if (it == Z.end()) {
                    W size = W(target.q) * src.q;
                    if (live + size > entry_limit)
                        throw std::runtime_error("selected local intermediate budget");
                    live += size;
                    it = Z.emplace(choice.first, std::vector<U>(size)).first;
                    peak_intermediate = std::max(peak_intermediate, live);
                }
                U factor = mul(ratio, choice.second);
                auto &acc = it->second;
                for (auto pos : picks.at(choice.first).at(zeta.nu))
                    for (int j = 0; j < src.q; j++) {
                        W k = W(pos.first) * src.q + j;
                        acc[k] = plus(acc[k], mul(factor, Y[W(pos.second) * src.q + j]));
                        scalar_updates++;
                    }
            }
        }
    }
    for (auto &item : Z) {
        const Node &out = nodes[item.first];
        auto value = pivot_coordinates(out, std::move(item.second), src.q);
        bool nonzero = false;
        for (U x : value)
            nonzero |= x != 0;
        if (!nonzero)
            continue;
        if (local_entries + value.size() > entry_limit)
            throw std::runtime_error("selected local matrix budget");
        local_entries += value.size();
        r.blocks.push_back({item.first, std::move(value)});
    }
    r.seconds = elapsed() - begin;
}
static bool local_group_mode = true, verify_local_group = false;
static std::atomic<W> local_group_comparisons{0}, local_group_compared_entries{0};
static void local_selected_grouped(int rid) {
    check();
    Row &r = rows[rid];
    Node &src = nodes[r.source];
    double begin = elapsed();
    if (src.d == 1) {
        local_gram(rid);
        return;
    }
    using Selection = std::unordered_map<Shape, std::vector<std::pair<int, int>>>;
    std::map<int, Selection> picks;
    std::unordered_map<Shape, bool> wanted;
    for (int tid : r.targets) {
        const Node &out = nodes[tid];
        auto &selection = picks[tid];
        for (int i = 0; i < out.q; i++) {
            int pivot = out.pivots[i];
            bool found = false;
            for (auto br : out.branches)
                if (br.off <= pivot && pivot < br.off + nodes[br.id].q) {
                    selection[nodes[br.id].nu].push_back({i, pivot - br.off});
                    wanted[nodes[br.id].nu] = true;
                    found = true;
                    break;
                }
            if (!found)
                throw std::runtime_error("unresolved target pivot");
        }
    }
    std::map<int, std::vector<U>> Z;
    W live = 0;
    struct Input {
        Branch source;
        const Block *lower;
    };
    std::map<int, std::vector<Input>> groups;
    for (auto sb : src.branches) {
        auto li = row_ids.find({sb.id, r.mask & ((1 << (src.d - 1)) - 1)});
        if (li == row_ids.end())
            continue;
        for (const auto &lower : rows[li->second].blocks)
            if (wanted.count(nodes[lower.target].nu))
                groups[lower.target].push_back({sb, &lower});
    }
    // A fixed common lower target keeps the same (nu,zeta,d) gate context
    // alive across all parents. Products and canonical pivot rows are unchanged.
    for (const auto &group : groups) {
        for (const auto &input : group.second) {
            auto sb = input.source;
            Node &eta = nodes[sb.id];
            const auto &lower = *input.lower;
            U ratio = embedding_ratio(src.nu, eta.nu, src.d);
            check();
            const Node &zeta = nodes[lower.target];
            std::vector<std::pair<int, U>> choices;
            for (auto g : gate(src.nu, eta.nu, zeta.nu, src.d, 1)) {
                auto it = r.where.find(g.first);
                if (it != r.where.end() && picks.at(it->second).count(zeta.nu))
                    choices.push_back({it->second, g.second});
            }
            if (choices.empty())
                continue;
            auto Y = dense(lower.A.data(), src.X.data() + W(sb.off) * src.q, zeta.q, src.q, eta.q);
            right_updates += W(zeta.q) * src.q * eta.q;
            for (auto choice : choices) {
                const Node &target = nodes[choice.first];
                auto it = Z.find(choice.first);
                if (it == Z.end()) {
                    W size = W(target.q) * src.q;
                    if (live + size > entry_limit)
                        throw std::runtime_error("selected local intermediate budget");
                    live += size;
                    it = Z.emplace(choice.first, std::vector<U>(size)).first;
                    peak_intermediate = std::max(peak_intermediate, live);
                }
                U factor = mul(ratio, choice.second);
                auto &acc = it->second;
                for (auto pos : picks.at(choice.first).at(zeta.nu))
                    for (int j = 0; j < src.q; j++) {
                        W k = W(pos.first) * src.q + j;
                        acc[k] = plus(acc[k], mul(factor, Y[W(pos.second) * src.q + j]));
                        scalar_updates++;
                    }
            }
        }
    }
    for (auto &item : Z) {
        const Node &out = nodes[item.first];
        auto value = pivot_coordinates(out, std::move(item.second), src.q);
        bool nonzero = false;
        for (U x : value)
            nonzero |= x != 0;
        if (!nonzero)
            continue;
        if (local_entries + value.size() > entry_limit)
            throw std::runtime_error("selected local matrix budget");
        local_entries += value.size();
        r.blocks.push_back({item.first, std::move(value)});
    }
    r.seconds = elapsed() - begin;
}
#include "pivot_mix.hpp"
static void local(int rid) {
    const Node &source = nodes[rows[rid].source];
    bool uniform = rows[rid].mask == (1 << source.d) - 1;
    for (int x : source.content)
        uniform &= x == source.content[0];
    if (!local_pivot_mode || !uniform) {
        local_gram(rid);
        return;
    }
    std::vector<Block> reference;
    if (verify_local_pivots) {
        local_gram(rid);
        reference = std::move(rows[rid].blocks);
        rows[rid].blocks.clear();
    }
    if (local_group_mode) {
        std::vector<Block> sequence_reference;
        if (verify_local_group) {
            local_selected(rid);
            sequence_reference = std::move(rows[rid].blocks);
            rows[rid].blocks.clear();
        }
        if (local_mix_mode) {
            std::vector<Block> mixed_reference;
            if (verify_local_mix) {
                local_selected_grouped(rid);
                mixed_reference = std::move(rows[rid].blocks);
                rows[rid].blocks.clear();
            }
            local_selected_mixed(rid);
            if (verify_local_mix) {
                const auto &got = rows[rid].blocks;
                if (got.size() != mixed_reference.size())
                    throw std::runtime_error("mixed local block count");
                for (size_t i = 0; i < got.size(); i++) {
                    if (got[i].target != mixed_reference[i].target || got[i].A != mixed_reference[i].A)
                        throw std::runtime_error("mixed local full matrix comparison");
                    local_mix_compared_entries += got[i].A.size();
                }
                local_mix_comparisons++;
            }
        } else
            local_selected_grouped(rid);
        if (verify_local_group) {
            const auto &got = rows[rid].blocks;
            if (got.size() != sequence_reference.size())
                throw std::runtime_error("grouped local block count");
            for (size_t i = 0; i < got.size(); i++) {
                if (got[i].target != sequence_reference[i].target || got[i].A != sequence_reference[i].A)
                    throw std::runtime_error("grouped local full matrix comparison");
                local_group_compared_entries += got[i].A.size();
            }
            local_group_comparisons++;
        }
    } else
        local_selected(rid);
    if (verify_local_pivots) {
        const auto &got = rows[rid].blocks;
        if (got.size() != reference.size())
            throw std::runtime_error("pivot local block count");
        for (size_t i = 0; i < got.size(); i++) {
            if (got[i].target != reference[i].target || got[i].A != reference[i].A)
                throw std::runtime_error("pivot local matrix comparison");
            compared_local_entries += got[i].A.size();
        }
    }
}
