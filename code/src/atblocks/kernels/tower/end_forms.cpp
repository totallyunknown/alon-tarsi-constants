// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// End forms of the folded square/hole tower, shared by the odd and the even kernel: exact symmetric factors
// of the end Gram forms, folded whole operators restricted to canonical pivot rows, composed
// blocks with input minors, Riesz maps and similitudes of the Hodge pairing, and the scalar end
// traces T_nu (scalar_trace, odd_trace). Uniform lower rows and bases only. Included after guard.hpp.
// Ordinary J uses two pivot sides; full mixed-matrix verification is optional; weighted forms of
// independent lower types may run in parallel (AT_ODD_FORM_WORKERS).
#include <set>
#include <functional>

struct SymFactor {
    Matrix rows;
    std::vector<U> diagonal;
};
static bool scalar_end = true, compare_end = false, verify_factors = false, allow_component = false;
static int column_batch = 32;
static std::atomic<W> factor_count{0}, factor_ranks{0}, factor_dimensions{0}, factor_sum_pivots{0};
static std::atomic<W> scalar_form_dense{0}, scalar_form_updates{0}, left_rank_sum{0}, left_dimension_sum{0};
static W released_basis_entries = 0, released_local_entries = 0, released_composed_entries = 0;
static W skipped_top_composed_entries = 0;
static SymFactor legacy_symmetric_factor(Matrix S, bool record = true) {
    if (S.r != S.c)
        throw std::runtime_error("symmetric factor shape");
    int n = S.r;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < i; j++)
            if (S.v[W(i) * n + j] != S.v[W(j) * n + i])
                throw std::runtime_error("factor symmetry");
    Matrix original;
    if (verify_factors)
        original = S;
    SymFactor result;
    result.rows.c = n;
    for (;;) {
        check();
        int i = 0, j = -1;
        while (i < n && !S.v[W(i) * n + i])
            i++;
        if (i == n) {
            bool found = false;
            for (int a = 0; a < n && !found; a++)
                for (int b = 0; b < a; b++)
                    if (S.v[W(a) * n + b]) {
                        i = a;
                        j = b;
                        found = true;
                        break;
                    }
            if (!found)
                break;
        }
        std::vector<U> row(n), v(n);
        U norm;
        if (j < 0) {
            std::copy_n(S.v.begin() + W(i) * n, n, row.begin());
            norm = S.v[W(i) * n + i];
        } else {
            for (int k = 0; k < n; k++)
                row[k] = plus(S.v[W(i) * n + k], S.v[W(j) * n + k]);
            norm = plus(S.v[W(i) * n + j], S.v[W(i) * n + j]);
            if (record)
                factor_sum_pivots++;
        }
        U inverse = inv(norm);
        for (int k = 0; k < n; k++)
            v[k] = mul(row[k], inverse);
        result.rows.v.insert(result.rows.v.end(), v.begin(), v.end());
        result.rows.r++;
        result.diagonal.push_back(norm);
        if (result.rows.r > n)
            throw std::runtime_error("symmetric factor rank");
        for (int a = 0; a < n; a++) {
            check();
            if (!v[a])
                continue;
            for (int b = 0; b <= a; b++) {
                U x = minus(S.v[W(a) * n + b], mul(v[a], row[b]));
                S.v[W(a) * n + b] = x;
                S.v[W(b) * n + a] = x;
            }
        }
    }
    if (verify_factors) {
        std::vector<U> got(W(n) * n);
        if (result.rows.r) {
            auto weighted = result.rows.v;
            for (int i = 0; i < result.rows.r; i++)
                for (int j = 0; j < n; j++)
                    weighted[W(i) * n + j] = mul(weighted[W(i) * n + j], result.diagonal[i]);
            got = dense(result.rows.v.data(), weighted.data(), n, n, result.rows.r, true);
        }
        if (got != original.v)
            throw std::runtime_error("full symmetric factor verification");
    }
    if (record) {
        factor_count++;
        factor_ranks += result.rows.r;
        factor_dimensions += n;
    }
    return result;
}
#include "../tower/factor.hpp"
struct WholeJob {
    int node;
    bool hole;
    Matrix value;
    SymFactor form;
};
struct ComposeJob {
    int row, target;
    bool hole;
    Matrix value;
    Matrix shared;
    bool shared_ready = false;
};
static std::vector<WholeJob> whole_jobs;
static std::vector<ComposeJob> compose_jobs;
static std::map<std::pair<int, bool>, int> whole_ids;
static std::map<std::tuple<int, int, bool>, int> compose_ids;
static std::vector<bool> full_basis;
static std::atomic<int> whole_done{0}, compose_done{0};
static std::atomic<W> folded_dense_terms{0}, folded_scalar_updates{0};
static bool dense_gate_mix = false;
static bool verify_whole_mix = std::getenv("AT_JACKSON_VERIFY_WHOLE_MIX") != nullptr;
static std::atomic<W> whole_mix_comparisons{0}, whole_mix_entries{0};
static std::atomic<W> gate_dense_terms{0};
static bool pairings_frozen = false;
static const Matrix &prepared_pairing(int lid, int rid, int m) {
    if (pairings_frozen) {
        auto it = pairings.find({lid, rid, m});
        if (it == pairings.end())
            throw std::runtime_error("unprepared parallel Hodge pairing");
        return it->second;
    }
    return pairing(lid, rid, m);
}
static void tower_jobs(std::vector<int> jobs, int threads, const std::function<void(int)> &body) {
    std::atomic<size_t> next{0};
    std::atomic<bool> failed{false};
    std::mutex mutex;
    std::string reason;
    auto work = [&]() {
        while (!failed.load()) {
            size_t k = next.fetch_add(1);
            if (k >= jobs.size())
                break;
            reset_work();
            try {
                check();
                body(jobs[k]);
            } catch (const std::exception &e) {
                std::lock_guard<std::mutex> lock(mutex);
                if (reason.empty())
                    reason = e.what();
                failed = true;
            }
        }
        reset_work();
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < std::min<int>(threads, jobs.size()); t++)
        pool.emplace_back(work);
    for (auto &t : pool)
        t.join();
    if (!reason.empty())
        throw std::runtime_error(reason);
}
static const Block *row_block(int rid, int target) {
    for (const auto &b : rows[rid].blocks)
        if (b.target == target)
            return &b;
    return nullptr;
}
static const Matrix &tower_whole(int id, bool hole) {
    const Matrix &result = whole_jobs.at(whole_ids.at({id, hole})).value;
    if (!result.r)
        throw std::runtime_error("unprepared whole operator");
    return result;
}
static const Matrix &composed(int rid, int target, bool hole) {
    const Matrix &result = compose_jobs.at(compose_ids.at({rid, target, hole})).value;
    if (!result.r)
        throw std::runtime_error("unprepared composed operator");
    return result;
}
static U context_scale(Shape nu, Shape child, int a, int b) {
    GTPath lower;
    for (int i = 1; i < a; i++)
        lower.push_back(shape_prefix(child, i));
    U den = chain_scale(lower, b);
    lower.push_back(nu);
    return mul(chain_scale(lower, b), inv(den));
}
static Matrix folded(int id, bool hole, const Matrix &Y) {
    check();
    const Node &source = nodes[id];
    int d = source.d;
    if (Y.r != source.D)
        throw std::runtime_error("folded input shape");
    // Group once by the common smaller representation. A scalar gate does not
    // depend on its internal coordinates, so T L is shared before mixing.
    std::map<int, std::vector<std::pair<int, int>>> groups;
    for (int bi = 0; bi < int(source.branches.size()); bi++) {
        int cid = source.branches[bi].id, rid = row_ids.at({cid, (1 << (d - 1)) - 1});
        for (const auto &block : rows[rid].blocks)
            groups[block.target].push_back({bi, rid});
    }
    Matrix answer(source.D, Y.c);
    for (const auto &group : groups) {
        check();
        int zid = group.first;
        const Node &zeta = nodes[zid];
        const auto &parents = group.second;
        Matrix images(parents.size(), zeta.q * Y.c);
        std::vector<U> mix(parents.size() * parents.size());
        for (int i = 0; i < int(parents.size()); i++) {
            auto br = source.branches[parents[i].first];
            const Node &eta = nodes[br.id];
            const Matrix &K = composed(parents[i].second, zid, hole);
            Matrix V;
            V.r = zeta.q;
            V.c = Y.c;
            V.v = dense(K.v.data(), Y.v.data() + W(br.off) * Y.c, zeta.q, Y.c, eta.q);
            folded_dense_terms += W(zeta.q) * Y.c * eta.q;
            std::copy(V.v.begin(), V.v.end(), images.v.begin() + W(i) * images.c);
            U ratio = embedding_ratio(source.nu, eta.nu, d);
            for (auto g : gate(source.nu, eta.nu, zeta.nu, d, hole ? 0 : 1)) {
                auto it = source.where.find(g.first);
                if (it == source.where.end())
                    continue;
                for (int j = 0; j < int(parents.size()); j++)
                    if (parents[j].first == it->second)
                        mix[W(j) * parents.size() + i] = mul(ratio, g.second);
            }
        }
        Matrix all_mixed;
        if (dense_gate_mix && W(parents.size()) * parents.size() * images.c >= 10000) {
            all_mixed = Matrix(images.r, images.c);
            // Bound each BLAS conversion tile, even when q_zeta * columns is large.
            int tile = std::max(1, std::min(images.c, 1000000 / std::max(1, images.r)));
            for (int start = 0; start < images.c; start += tile) {
                int nc = std::min(tile, images.c - start);
                Matrix B(images.r, nc);
                for (int i = 0; i < images.r; i++)
                    std::copy_n(images.v.begin() + W(i) * images.c + start, nc, B.v.begin() + W(i) * nc);
                auto value = dense(mix.data(), B.v.data(), images.r, nc, images.r);
                for (int i = 0; i < images.r; i++)
                    std::copy_n(value.begin() + W(i) * nc, nc, all_mixed.v.begin() + W(i) * images.c + start);
                gate_dense_terms += W(images.r) * images.r * nc;
            }
        }
        if (verify_whole_mix && all_mixed.r) {
            for (int j = 0; j < images.r; j++)
                for (int k = 0; k < images.c; k++) {
                    U want = 0;
                    for (int i = 0; i < images.r; i++)
                        want = plus(want, mul(mix[W(j) * images.r + i], images.v[W(i) * images.c + k]));
                    if (want != all_mixed.v[W(j) * images.c + k])
                        throw std::runtime_error("whole mixed matrix versus scalar reference");
                }
            whole_mix_comparisons++;
            whole_mix_entries += all_mixed.v.size();
        }
        for (int j = 0; j < int(parents.size()); j++) {
            auto br = source.branches[parents[j].first];
            const Node &lam = nodes[br.id];
            Matrix mixed(zeta.q, Y.c);
            if (all_mixed.r)
                std::copy_n(all_mixed.v.begin() + W(j) * all_mixed.c, mixed.v.size(), mixed.v.begin());
            else
                for (int i = 0; i < int(parents.size()); i++) {
                    U factor = mix[W(j) * parents.size() + i];
                    if (!factor)
                        continue;
                    for (W k = 0; k < mixed.v.size(); k++)
                        mixed.v[k] = plus(mixed.v[k], mul(factor, images.v[W(i) * images.c + k]));
                    folded_scalar_updates += mixed.v.size();
                }
            for (int i = 0; i < zeta.q; i++)
                for (int k = 0; k < Y.c; k++)
                    mixed.v[W(i) * Y.c + k] = mul(mixed.v[W(i) * Y.c + k], zeta.norms[i]);
            const Block *L = row_block(parents[j].second, zid);
            if (!L)
                throw std::runtime_error("missing local block");
            auto out = dense(L->A.data(), mixed.v.data(), lam.q, Y.c, zeta.q, true);
            folded_dense_terms += W(lam.q) * Y.c * zeta.q;
            U scale = mul(context_scale(source.nu, lam.nu, d, d),
                          mul(context_scale(lam.nu, zeta.nu, d, d - 1), norm_factor(lam.nu, zeta.nu, d)));
            for (int i = 0; i < lam.q; i++) {
                U factor = mul(scale, lam.inorms[i]);
                for (int k = 0; k < Y.c; k++) {
                    W to = W(br.off + i) * Y.c + k;
                    answer.v[to] = plus(answer.v[to], mul(factor, out[W(i) * Y.c + k]));
                }
            }
        }
    }
    return answer;
}
#include "../tower/pivot_whole.hpp"
static void build_layout(int id) {
    Node &n = nodes[id];
    if (n.d == 1)
        throw std::runtime_error("scalar layout without basis");
    for (int cid : n.child_ids) {
        const Node &c = nodes[cid];
        if (c.norms.size() != size_t(c.q))
            throw std::runtime_error("layout requires canonical child");
        U f = norm_factor(n.nu, c.nu, n.d);
        n.where[c.nu] = n.branches.size();
        n.branches.push_back({cid, n.D, f});
        n.D += c.q;
        for (U x : c.norms)
            n.ambient_norms.push_back(mul(f, x));
    }
}
static void legacy_build_whole(int wid) {
    auto &job = whole_jobs[wid];
    const Node &node = nodes[job.node];
    if (node.d == 1) {
        job.value = Matrix(1, 1);
        job.value.v[0] = 1;
        return;
    }
    Matrix X;
    X.r = node.D;
    X.c = node.q;
    X.v = node.X;
    Matrix raw = pivot_whole ? folded_pivot_rows(job.node, job.hole, X) : folded(job.node, job.hole, X);
    std::vector<U> selected(W(node.q) * node.q);
    for (int i = 0; i < node.q; i++)
        std::copy_n(raw.v.begin() + W(pivot_whole ? i : node.pivots[i]) * node.q, node.q,
                    selected.begin() + W(i) * node.q);
    Matrix answer;
    answer.r = answer.c = node.q;
    answer.v = pivot_coordinates(node, std::move(selected), node.q);
    if (verify_pivot_whole) {
        Matrix full = folded(job.node, job.hole, X);
        std::vector<U> reference(W(node.q) * node.q);
        for (int i = 0; i < node.q; i++)
            std::copy_n(full.v.begin() + W(node.pivots[i]) * node.q, node.q,
                        reference.begin() + W(i) * node.q);
        if (reference != raw.v)
            throw std::runtime_error("pivot whole selected ambient rows versus full folding");
        reference = pivot_coordinates(node, std::move(reference), node.q);
        if (reference != answer.v)
            throw std::runtime_error("pivot whole matrix versus full folding");
        pivot_whole_checks++;
        pivot_whole_entries += reference.size();
    }
    for (int i = 0; i < answer.r; i++)
        for (int j = 0; j < i; j++)
            if (mul(node.norms[i], answer.v[W(i) * answer.c + j]) !=
                mul(node.norms[j], answer.v[W(j) * answer.c + i]))
                throw std::runtime_error("whole self-adjunction");
    job.value = std::move(answer);
}
#include "../tower/input_minor.hpp"
static void build_composed(int cid) {
    auto &job = compose_jobs[cid];
    const Node &source = nodes[rows[job.row].source];
    const Node &target = nodes[job.target];
    const Block *L = row_block(job.row, job.target);
    Matrix answer(target.q, source.q);
    if (L) {
        const Matrix &T = tower_whole(job.target, job.hole);
        answer.v = dense(T.v.data(), L->A.data(), target.q, source.q, target.q);
    }
    job.value = std::move(answer);
}
static Matrix riesz_basis(int lid, int rid, const Matrix &Y, int m) {
    const Node &left = nodes[lid];
    const Node &right = nodes[rid];
    if (Y.r != left.q)
        throw std::runtime_error("riesz shape");
    const Matrix &J = prepared_pairing(lid, rid, m);
    Matrix result;
    result.r = right.q;
    result.c = Y.c;
    result.v = dense(J.v.data(), Y.v.data(), right.q, Y.c, left.q, true);
    for (int i = 0; i < result.r; i++)
        for (int j = 0; j < result.c; j++)
            result.v[W(i) * result.c + j] = mul(result.v[W(i) * result.c + j], right.inorms[i]);
    return result;
}
static Matrix riesz_ambient(int lid, int rid, const Matrix &Y, int m) {
    const Node &left = nodes[lid];
    const Node &right = nodes[rid];
    if (Y.r != left.D)
        throw std::runtime_error("ambient riesz shape");
    Matrix result(right.D, Y.c);
    for (auto lb : left.branches) {
        const Node &child = nodes[lb.id];
        auto rb = right.branches.at(right.where.at(complement(child.nu, child.d, m)));
        Matrix piece(child.q, Y.c);
        std::copy_n(Y.v.begin() + W(lb.off) * Y.c, piece.v.size(), piece.v.begin());
        Matrix V = riesz_basis(lb.id, rb.id, piece, m);
        U den = 1;
        for (int i = 0; i < child.d; i++)
            for (int j = i + 1; j < child.d; j++)
                den = mul(den, part(child.nu, i) - i - part(child.nu, j) + j);
        U factor = mul((weight(child.nu) & 1) ? P - 1 : 1, inv(mul(den, rb.factor)));
        for (W k = 0; k < V.v.size(); k++)
            result.v[W(rb.off) * Y.c + k] = mul(factor, V.v[k]);
    }
    return result;
}
static U similitude_basis(int lid, int rid, int m) {
    const Node &left = nodes[lid];
    const Node &right = nodes[rid];
    const Matrix &J = prepared_pairing(lid, rid, m);
    U sum = 0;
    for (int i = 0; i < right.q; i++)
        sum = plus(sum, mul(mul(J.v[i], J.v[i]), right.inorms[i]));
    return mul(sum, left.inorms[0]);
}
static U similitude_ambient(int lid, int rid, int m) {
    const Node &left = nodes[lid];
    const Node &right = nodes[rid];
    auto lb = left.branches.front();
    const Node &child = nodes[lb.id];
    auto rb = right.branches.at(right.where.at(complement(child.nu, child.d, m)));
    U den = 1;
    for (int i = 0; i < child.d; i++)
        for (int j = i + 1; j < child.d; j++)
            den = mul(den, part(child.nu, i) - i - part(child.nu, j) + j);
    return mul(similitude_basis(lb.id, rb.id, m), inv(mul(mul(den, den), mul(lb.factor, rb.factor))));
}
static Matrix contraction(const Node &left, const std::vector<U> &metrics, const Matrix &Wm, const Matrix &Z,
                          U scale) {
    if (Wm.r != Z.r || Wm.c != Z.c || Wm.c != left.q || metrics.size() != size_t(Z.r))
        throw std::runtime_error("contraction shape");
    Matrix weighted = Z;
    for (int i = 0; i < Z.r; i++)
        for (int j = 0; j < Z.c; j++)
            weighted.v[W(i) * Z.c + j] = mul(weighted.v[W(i) * Z.c + j], metrics[i]);
    Matrix K;
    K.r = K.c = left.q;
    K.v = dense(Wm.v.data(), weighted.v.data(), K.r, K.c, Z.r, true);
    U invscale = inv(scale);
    for (int i = 0; i < K.r; i++) {
        U f = mul(left.inorms[i], invscale);
        for (int j = 0; j < K.c; j++)
            K.v[W(i) * K.c + j] = mul(K.v[W(i) * K.c + j], f);
    }
    return K;
}
static void build_whole_factor(int wid) {
    auto &job = whole_jobs[wid];
    const Node &node = nodes[job.node];
    Matrix S = job.value;
    for (int i = 0; i < S.r; i++)
        for (int j = 0; j < S.c; j++)
            S.v[W(i) * S.c + j] = mul(S.v[W(i) * S.c + j], node.norms[i]);
    job.form = symmetric_factor(std::move(S));
}
static void build_shared_factor(int cid) {
    auto &job = compose_jobs[cid];
    const Block *L = row_block(job.row, job.target);
    const auto &F = whole_jobs.at(whole_ids.at({job.target, job.hole})).form;
    job.shared = Matrix(F.rows.r, nodes[rows[job.row].source].q);
    if (L && F.rows.r)
        job.shared.v = dense(F.rows.v.data(), L->A.data(), F.rows.r, job.shared.c, F.rows.c);
    job.shared_ready = true;
}
static int form_workers = 1;
static std::atomic<W> parallel_form_calls{0};
static U weighted_form(int id, const Matrix &Y, const std::vector<U> &weights) {
    check();
    const Node &source = nodes[id];
    int d = source.d;
    if (Y.r != source.D || Y.c != int(weights.size()))
        throw std::runtime_error("weighted form shape");
    std::map<int, std::vector<std::pair<int, int>>> groups;
    for (int bi = 0; bi < int(source.branches.size()); bi++) {
        int rid = row_ids.at({source.branches[bi].id, (1 << (d - 1)) - 1});
        for (const auto &block : rows[rid].blocks)
            groups[block.target].push_back({bi, rid});
    }

    std::vector<int> keys;
    std::vector<W> costs;
    for (const auto &group : groups) {
        keys.push_back(group.first);
        W cost = 0;
        int rank = whole_jobs.at(whole_ids.at({group.first, true})).form.rows.r;
        for (auto parent : group.second)
            cost += W(rank) * Y.c * nodes[source.branches[parent.first].id].q;
        costs.push_back(cost);
    }
    std::vector<int> jobs(keys.size());
    std::vector<U> partial(keys.size());
    for (int i = 0; i < int(jobs.size()); i++)
        jobs[i] = i;
    std::stable_sort(jobs.begin(), jobs.end(), [&](int i, int j) { return costs[i] > costs[j]; });
    auto run_group = [&](int index) {
        U result = 0;
        const auto &group = *groups.find(keys[index]);
        check();
        int zid = group.first;
        const Node &zeta = nodes[zid];
        const auto &parents = group.second;
        const auto &F = whole_jobs.at(whole_ids.at({zid, true})).form;
        int rank = F.rows.r;
        if (!rank)
            return;
        Matrix images(parents.size(), rank * Y.c);
        std::vector<U> mix(parents.size() * parents.size());
        for (int i = 0; i < int(parents.size()); i++) {
            auto br = source.branches[parents[i].first];
            const Node &eta = nodes[br.id];
            const auto &K = compose_jobs.at(compose_ids.at({parents[i].second, zid, true}));
            if (!K.shared_ready)
                throw std::runtime_error("unprepared shared factor");
            auto V = dense(K.shared.v.data(), Y.v.data() + W(br.off) * Y.c, rank, Y.c, eta.q);
            std::copy(V.begin(), V.end(), images.v.begin() + W(i) * images.c);
            scalar_form_dense += W(rank) * Y.c * eta.q;
            U ratio = embedding_ratio(source.nu, eta.nu, d);
            for (auto edge : gate(source.nu, eta.nu, zeta.nu, d, 0)) {
                auto it = source.where.find(edge.first);
                if (it == source.where.end())
                    continue;
                for (int j = 0; j < int(parents.size()); j++)
                    if (parents[j].first == it->second)
                        mix[W(j) * parents.size() + i] = mul(ratio, edge.second);
            }
        }
        Matrix all_mixed;
        if (dense_gate_mix && W(parents.size()) * parents.size() * images.c >= 10000) {
            all_mixed = Matrix(images.r, images.c);
            int tile = std::max(1, std::min(images.c, 1000000 / std::max(1, images.r)));
            for (int start = 0; start < images.c; start += tile) {
                int nc = std::min(tile, images.c - start);
                Matrix B(images.r, nc);
                for (int i = 0; i < images.r; i++)
                    std::copy_n(images.v.begin() + W(i) * images.c + start, nc, B.v.begin() + W(i) * nc);
                auto value = dense(mix.data(), B.v.data(), images.r, nc, images.r);
                for (int i = 0; i < images.r; i++)
                    std::copy_n(value.begin() + W(i) * nc, nc, all_mixed.v.begin() + W(i) * images.c + start);
                gate_dense_terms += W(images.r) * images.r * nc;
            }
        }
        for (int j = 0; j < int(parents.size()); j++) {
            auto br = source.branches[parents[j].first];
            const Node &lam = nodes[br.id];
            Matrix mixed(rank, Y.c);
            U scale =
                mul(br.factor,
                    mul(context_scale(source.nu, lam.nu, d, d),
                        mul(context_scale(lam.nu, zeta.nu, d, d - 1), norm_factor(lam.nu, zeta.nu, d))));
            if (all_mixed.r) {
                for (W k = 0; k < mixed.v.size(); k++)
                    mixed.v[k] = mul(scale, all_mixed.v[W(j) * all_mixed.c + k]);
            } else
                for (int i = 0; i < int(parents.size()); i++) {
                    U f = mul(scale, mix[W(j) * parents.size() + i]);
                    if (!f)
                        continue;
                    for (W k = 0; k < mixed.v.size(); k++)
                        mixed.v[k] = plus(mixed.v[k], mul(f, images.v[W(i) * images.c + k]));
                    scalar_form_updates += mixed.v.size();
                }
            for (int i = 0; i < rank; i++)
                for (int k = 0; k < Y.c; k++) {
                    U x = mul(images.v[W(j) * images.c + W(i) * Y.c + k], mixed.v[W(i) * Y.c + k]);
                    result = plus(result, mul(x, mul(F.diagonal[i], weights[k])));
                }
        }
        partial[index] = result;
    };
    W cost = 0;
    for (W c : costs)
        cost += c;
    if (form_workers > 1 && cost >= 10000000 && jobs.size() > 1) {
        parallel_form_calls++;
        tower_jobs(jobs, form_workers, run_group);
    } else
        for (int job : jobs)
            run_group(job);
    U result = 0;
    for (U value : partial)
        result = plus(result, value);
    return result;
}
static U scalar_trace(const EndType &t, int n) {
    int a = n / 2, b = a + 1, m = n - 1;
    const Node &left = nodes[t.left];
    const Node &right = nodes[t.right];
    const Node &dl = nodes[t.dl];
    Matrix I(left.q, left.q);
    for (int i = 0; i < left.q; i++)
        I.v[W(i) * left.q + i] = 1;
    Matrix Zl = riesz_basis(t.left, t.dl, I, m), Wl = multiply(tower_whole(t.dl, true), Zl);
    Matrix M = contraction(left, dl.norms, Wl, Zl, similitude_basis(t.left, t.dl, m));
    for (int i = 0; i < M.r; i++)
        for (int j = 0; j < M.c; j++)
            M.v[W(i) * M.c + j] = mul(M.v[W(i) * M.c + j], left.inorms[j]);
    SymFactor F = symmetric_factor(std::move(M));
    left_rank_sum += F.rows.r;
    left_dimension_sum += left.q;
    int rid = row_ids.at({t.left, (1 << a) - 1});
    U result = 0;
    for (int start = 0; start < F.rows.r; start += column_batch) {
        check();
        int width = std::min(column_batch, F.rows.r - start);
        Matrix input(left.q, width), C(right.D, width);
        std::vector<U> weights(F.diagonal.begin() + start, F.diagonal.begin() + start + width);
        for (int i = 0; i < left.q; i++)
            for (int j = 0; j < width; j++)
                input.v[W(i) * width + j] = F.rows.v[W(start + j) * left.q + i];
        for (auto br : right.branches) {
            const Matrix &K = composed(rid, br.id, false);
            U f = context_scale(t.nu, nodes[br.id].nu, b, a);
            auto V = dense(K.v.data(), input.v.data(), K.r, width, K.c);
            for (W k = 0; k < V.size(); k++)
                C.v[W(br.off) * width + k] = mul(f, V[k]);
        }
        Matrix Z = riesz_ambient(t.right, t.dr, C, m);
        result = plus(result, weighted_form(t.dr, Z, weights));
    }
    return mul(result, inv(similitude_ambient(t.right, t.dr, m)));
}
static U odd_trace(const EndType &t, int n) {
    int a = n / 2, b = a + 1, m = n - 1;
    const Node &left = nodes[t.left];
    const Node &right = nodes[t.right];
    const Node &dl = nodes[t.dl];
    const Node &dr = nodes[t.dr];
    Matrix I(left.q, left.q);
    for (int i = 0; i < left.q; i++)
        I.v[W(i) * left.q + i] = 1;
    Matrix Zl = riesz_basis(t.left, t.dl, I, m), Wl = multiply(tower_whole(t.dl, true), Zl);
    Matrix A = contraction(left, dl.norms, Wl, Zl, similitude_basis(t.left, t.dl, m));
    int rid = row_ids.at({t.left, (1 << a) - 1});
    Matrix C(right.D, left.q);
    for (auto br : right.branches) {
        const Matrix &K = composed(rid, br.id, false);
        U f = context_scale(t.nu, nodes[br.id].nu, b, a);
        for (W k = 0; k < K.v.size(); k++)
            C.v[W(br.off) * C.c + k] = mul(f, K.v[k]);
    }
    Matrix Z = riesz_ambient(t.right, t.dr, C, m), Wm = folded(t.dr, true, Z);
    Matrix K = contraction(left, dr.ambient_norms, Wm, Z, similitude_ambient(t.right, t.dr, m));
    U value = 0;
    for (int i = 0; i < A.r; i++)
        for (int j = 0; j < A.c; j++)
            value = plus(value, mul(A.v[W(i) * A.c + j], K.v[W(j) * K.c + i]));
    return value;
}
