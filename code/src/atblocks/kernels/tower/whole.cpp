// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Small basis panel with canonical-prefix validation.
// Cached exact diagonal-block pivot solves.
// Shared compiled exact AT contraction. Uses the row kernel and
// bases. No full GT weight-space basis or sign quadrature is constructed.
#define ATBLOCKS_LOCAL thread_local
#include "local_rows.cpp"
#include <atomic>
#include <mutex>
#include <thread>
struct PhaseStats {
    W basis = 0, local = 0, fe = 0, swaps = 0, gates = 0, requests = 0, hits = 0, blas = 0, terms = 0,
      peak_fe = 0, peak_swaps = 0, peak_gates = 0, peak_z = 0;
};
static PhaseStats phase_stats;
static void reset_work() {
    triangular_collect();
#ifdef ATBLOCKS_BASIS_PANEL
    basis_panel_collect();
#endif
    reset_gate_context();
    contexts.clear();
    gates.clear();
    scales.clear();
    fe_edges = swap_entries = fe_apply_updates = bilinear_updates = orthogonal_updates = diag_updates =
        basis_entries = 0;
    swap_calls = projector_columns = peak_swap = gate_entries = gate_peak = gate_updates = local_entries =
        gate_requests = gate_cache_hits = gate_live_peak = 0;
    right_updates = left_updates = scalar_updates = peak_intermediate = blas_calls = blas_terms = 0;
}
static void run_phase(bool basis, int threads, int &completed) {
    int count = basis ? nodes.size() : rows.size();
    std::mutex mutex;
    std::string failure;
    for (int depth = 1; depth <= 8; depth++) {
        std::vector<int> jobs;
        for (int id = 0; id < count; id++)
            if ((basis ? nodes[id].d : nodes[rows[id].source].d) == depth)
                jobs.push_back(id);
        std::vector<W> priority(count);
        for (int id : jobs) {
            if (basis) {
                W D = 0;
                for (int child : nodes[id].child_ids)
                    D += nodes[child].q;
                priority[id] = D * nodes[id].q * nodes[id].q;
            } else {
                const auto &r = rows[id];
                for (int t : r.targets)
                    priority[id] += (W)nodes[r.source].q * nodes[t].q * nodes[t].D;
            }
        }
        std::stable_sort(jobs.begin(), jobs.end(), [&](int x, int y) { return priority[x] > priority[y]; });
        std::atomic<size_t> next{0};
        std::atomic<bool> failed{false};
        std::vector<std::thread> pool;
        auto work = [&]() {
            while (!failed.load()) {
                size_t job = next.fetch_add(1);
                if (job >= jobs.size())
                    break;
                reset_work();
                try {
                    if (basis)
                        build(jobs[job]);
                    else
                        local(jobs[job]);
                    std::lock_guard<std::mutex> lock(mutex);
                    completed++;
                    auto &s = phase_stats;
                    s.basis += basis_entries;
                    s.local += local_entries;
                    s.fe += fe_edges;
                    s.swaps += swap_entries;
                    s.gates += gate_entries;
                    s.requests += gate_requests;
                    s.hits += gate_cache_hits;
                    s.blas += blas_calls;
                    s.terms += blas_terms;
                    s.peak_fe = std::max(s.peak_fe, fe_edges);
                    s.peak_swaps = std::max(s.peak_swaps, swap_entries);
                    s.peak_gates = std::max(s.peak_gates, gate_live_peak);
                    s.peak_z = std::max(s.peak_z, peak_intermediate);
                } catch (const std::exception &e) {
                    std::lock_guard<std::mutex> lock(mutex);
                    if (failure.empty())
                        failure = e.what();
                    failed = true;
                }
            }
            reset_work();
        };
        if (threads == 1)
            work();
        else {
            for (int i = 0; i < std::min<int>(threads, jobs.size()); i++)
                pool.emplace_back(work);
            for (auto &worker : pool)
                worker.join();
        }
        if (!failure.empty())
            throw std::runtime_error(failure);
    }
}
using GTPath = std::vector<Shape>;
struct Matrix {
    int r = 0, c = 0;
    std::vector<U> v;
    Matrix() = default;
    Matrix(int rr, int cc) : r(rr), c(cc), v((W)rr * cc) {};
};
static Matrix multiply(const Matrix &A, const Matrix &B) {
    if (A.c != B.r)
        throw std::runtime_error("matrix shape");
    Matrix C;
    C.r = A.r;
    C.c = B.c;
    C.v = dense(A.v.data(), B.v.data(), A.r, B.c, A.c);
    return C;
}
static Matrix transpose(const Matrix &A) {
    Matrix B(A.c, A.r);
    for (int i = 0; i < A.r; i++)
        for (int j = 0; j < A.c; j++)
            B.v[(W)j * B.c + i] = A.v[(W)i * A.c + j];
    return B;
}
static Matrix solve(Matrix A, Matrix B) {
    if (A.r != A.c || A.r != B.r)
        throw std::runtime_error("solve shape");
    int n = A.r;
    for (int k = 0; k < n; k++) {
        check();
        int pivot = k;
        while (pivot < n && !A.v[(W)pivot * n + k])
            pivot++;
        if (pivot == n)
            throw std::runtime_error("singular solve");
        if (pivot != k) {
            for (int j = 0; j < n; j++)
                std::swap(A.v[(W)pivot * n + j], A.v[(W)k * n + j]);
            for (int j = 0; j < B.c; j++)
                std::swap(B.v[(W)pivot * B.c + j], B.v[(W)k * B.c + j]);
        }
        U f = inv(A.v[(W)k * n + k]);
        for (int j = k; j < n; j++)
            A.v[(W)k * n + j] = mul(A.v[(W)k * n + j], f);
        for (int j = 0; j < B.c; j++)
            B.v[(W)k * B.c + j] = mul(B.v[(W)k * B.c + j], f);
        for (int i = 0; i < n; i++)
            if (i != k) {
                U c = A.v[(W)i * n + k];
                if (!c)
                    continue;
                for (int j = k; j < n; j++)
                    A.v[(W)i * n + j] = minus(A.v[(W)i * n + j], mul(c, A.v[(W)k * n + j]));
                for (int j = 0; j < B.c; j++)
                    B.v[(W)i * B.c + j] = minus(B.v[(W)i * B.c + j], mul(c, B.v[(W)k * B.c + j]));
            }
    }
    return B;
}
static Shape content_code(const std::vector<int> &c) {
    Shape value = 0;
    for (size_t i = 0; i < c.size(); i++)
        value |= Shape(c[i]) << (5 * i);
    return value;
}
static std::map<std::tuple<Shape, int, Shape>, int> node_ids;
static int node_id(Shape nu, const std::vector<int> &c) {
    auto it = node_ids.find({nu, int(c.size()), content_code(c)});
    return it == node_ids.end() ? -1 : it->second;
}
static Shape complement(Shape nu, int d, int m) {
    Shape result = 0;
    for (int i = 0; i < d; i++)
        result |= Shape(m - part(nu, d - 1 - i)) << (5 * i);
    return result;
}
struct Selection {
    std::vector<GTPath> paths;
    Matrix E;
};
static std::map<int, Selection> selections;
static W selection_entries = 0, pairing_entries = 0, end_entries = 0, path_products = 0;
static double selection_seconds = 0, pairing_seconds = 0, block_seconds = 0;
static const Selection &select(int id) {
    auto found = selections.find(id);
    if (found != selections.end())
        return found->second;
    check();
    Node &n = nodes[id];
    double begin = elapsed(), before = selection_seconds;
    Selection s;
    s.E = Matrix(n.q, n.q);
    if (n.d == 1) {
        s.paths = {{n.nu}};
        s.E.v[0] = 1;
    } else {
        std::vector<int> pivots;
        std::vector<std::vector<U>> echelon;
        for (auto br : n.branches) {
            Node &child = nodes[br.id];
            const auto &cs = select(br.id);
            auto candidates = dense(cs.E.v.data(), n.X.data() + (W)br.off * n.q, child.q, n.q, child.q);
            for (int i = 0; i < child.q && int(s.paths.size()) < n.q; i++) {
                check();
                std::vector<U> v(candidates.begin() + (W)i * n.q, candidates.begin() + (W)(i + 1) * n.q);
                for (size_t k = 0; k < pivots.size(); k++) {
                    U c = v[pivots[k]];
                    if (c)
                        for (int j = 0; j < n.q; j++)
                            v[j] = minus(v[j], mul(c, echelon[k][j]));
                }
                int pivot = 0;
                while (pivot < n.q && !v[pivot])
                    pivot++;
                if (pivot == n.q)
                    continue;
                U factor = inv(v[pivot]);
                for (U &x : v)
                    x = mul(x, factor);
                int row = s.paths.size();
                std::copy(candidates.begin() + (W)i * n.q, candidates.begin() + (W)(i + 1) * n.q,
                          s.E.v.begin() + (W)row * n.q);
                auto pattern = cs.paths[i];
                pattern.push_back(n.nu);
                s.paths.push_back(std::move(pattern));
                pivots.push_back(pivot);
                echelon.push_back(std::move(v));
            }
            if (int(s.paths.size()) == n.q)
                break;
        }
        if (int(s.paths.size()) != n.q)
            throw std::runtime_error("selector rank");
    }
    selection_entries += s.E.v.size();
    if (selection_entries > entry_limit)
        throw std::runtime_error("selector entry budget");
    selection_seconds += elapsed() - begin - (selection_seconds - before);
    return selections.emplace(id, std::move(s)).first->second;
}
static U insert_scale(const GTPath &pattern, int pos) {
    int r = pattern.size();
    Shape top = pattern.back();
    U num = 1, den = 1;
    for (int t = pos; t < r; t++)
        den = mul(den, fact[part(top, t)]);
    if (pos)
        for (int t = 0; t < pos; t++) {
            num = mul(num, fact[part(pattern[pos - 1], t) + pos - t]);
            den = mul(den, fact[part(top, t) + pos - t]);
        }
    for (int i = pos + 1; i < r; i++)
        for (int t = 0; t < i; t++) {
            num = mul(num, part(pattern[i - 1], t) + i - t);
            den = mul(den, part(top, t) + i - t);
        }
    return mul(num, inv(den));
}
static U chain_scale(const GTPath &path, int b) {
    int a = path.size();
    U factor = 1;
    for (int k = 0; k < a; k++) {
        Shape mu = path[a - 1 - k];
        GTPath dummy;
        for (int i = 1; i <= b; i++)
            dummy.push_back(shape_prefix(mu, i));
        for (int j = 1; j <= k; j++)
            dummy.push_back(path[a - 1 - k + j]);
        factor = mul(factor, insert_scale(dummy, b));
    }
    GTPath pattern = path;
    U embedding = 1;
    for (int i = 0; i < b; i++) {
        embedding = mul(embedding, insert_scale(pattern, 0));
        pattern.insert(pattern.begin(), 0);
    }
    return mul(factor, inv(embedding));
}
static std::map<std::tuple<Shape, int, int, bool>, Matrix> end_blocks;
static const Matrix &whole_block(Shape nu, int a, int b, bool hole) {
    auto key = std::make_tuple(nu, a, b, hole);
    auto found = end_blocks.find(key);
    if (found != end_blocks.end())
        return found->second;
    double begin = elapsed();
    int input = node_id(nu, std::vector<int>(b, hole ? b - 1 : a)),
        output = node_id(nu, std::vector<int>(a, hole ? a - 1 : b));
    if (input < 0 || output < 0)
        throw std::runtime_error("missing endpoint basis");
    Node &in = nodes[input];
    const auto &s = select(output);
    Matrix G(nodes[output].q, in.q);
    for (int p = 0; p < int(s.paths.size()); p++) {
        check();
        const auto &path = s.paths[p];
        std::vector<const Block *> edges;
        bool zero = false;
        for (int k = 0; k < a; k++) {
            Shape mu = path[a - 1 - k], lam = k + 1 < a ? path[a - 2 - k] : 0;
            std::vector<int> c(b, a - k);
            int mask = (1 << b) - 1;
            if (hole) {
                for (int j = 0; j < b; j++)
                    c[j] = j < k ? b - k : b - k - 1;
                mask ^= 1 << k;
            }
            int sid = node_id(mu, c);
            if (sid < 0) {
                zero = true;
                break;
            }
            auto ri = row_ids.find({sid, mask});
            if (ri == row_ids.end()) {
                zero = true;
                break;
            }
            const Block *edge = nullptr;
            for (const auto &candidate : rows[ri->second].blocks)
                if (nodes[candidate.target].nu == lam) {
                    edge = &candidate;
                    break;
                }
            if (!edge) {
                zero = true;
                break;
            }
            edges.push_back(edge);
        }
        if (zero)
            continue;
        Matrix row(1, 1);
        row.v[0] = 1;
        for (auto it = edges.rbegin(); it != edges.rend(); ++it) {
            const auto &edge = **it;
            int rank = nodes[edge.target].q;
            int cols = edge.A.size() / rank;
            Matrix next;
            next.r = 1;
            next.c = cols;
            next.v = dense(row.v.data(), edge.A.data(), 1, cols, rank);
            row = std::move(next);
            path_products += (W)rank * cols;
        }
        U scale = chain_scale(path, b);
        for (int j = 0; j < in.q; j++)
            G.v[(W)p * in.q + j] = mul(row.v[j], scale);
    }
    Matrix answer = solve(s.E, std::move(G));
    end_entries += answer.v.size();
    if (end_entries > entry_limit)
        throw std::runtime_error("end block budget");
    block_seconds += elapsed() - begin;
    return end_blocks.emplace(key, std::move(answer)).first->second;
}
static std::map<std::tuple<int, int, int>, Matrix> pairings;
static const Matrix &pairing(int lid, int rid, int m) {
    auto key = std::make_tuple(lid, rid, m);
    auto found = pairings.find(key);
    if (found != pairings.end())
        return found->second;
    double begin = elapsed(), before = pairing_seconds;
    Node &L = nodes[lid];
    Node &R = nodes[rid];
    if (L.q != R.q || complement(L.nu, L.d, m) != R.nu)
        throw std::runtime_error("pairing endpoints");
    Matrix J(L.q, R.q);
    if (L.d == 1)
        J.v[0] = 1;
    else
        for (auto lb : L.branches) {
            Node &child = nodes[lb.id];
            Shape dual = complement(child.nu, child.d, m);
            auto ri = R.where.find(dual);
            if (ri == R.where.end())
                throw std::runtime_error("pairing child");
            auto rb = R.branches[ri->second];
            Node &other = nodes[rb.id];
            const Matrix &lower = pairing(lb.id, rb.id, m);
            Matrix A(child.q, L.q), B(other.q, R.q);
            std::copy_n(L.X.begin() + (W)lb.off * L.q, A.v.size(), A.v.begin());
            std::copy_n(R.X.begin() + (W)rb.off * R.q, B.v.size(), B.v.begin());
            auto middle = multiply(lower, B);
            Matrix term;
            term.r = L.q;
            term.c = R.q;
            term.v = dense(A.v.data(), middle.v.data(), L.q, R.q, child.q, true);
            U den = 1;
            for (int i = 0; i < child.d; i++)
                for (int j = i + 1; j < child.d; j++)
                    den = mul(den, part(child.nu, i) - i - part(child.nu, j) + j);
            U f = mul((weight(child.nu) & 1) ? P - 1 : 1, inv(den));
            for (W k = 0; k < J.v.size(); k++)
                J.v[k] = plus(J.v[k], mul(f, term.v[k]));
        }
    pairing_entries += J.v.size();
    if (pairing_entries > entry_limit)
        throw std::runtime_error("pairing entry budget");
    pairing_seconds += elapsed() - begin - (pairing_seconds - before);
    return pairings.emplace(key, std::move(J)).first->second;
}
static Matrix dual_action(const Matrix &H, const Matrix &J) {
    auto jt = transpose(J);
    return solve(jt, multiply(transpose(H), jt));
}
static U trace(const Matrix &M) {
    U t = 0;
    for (int i = 0; i < M.r; i++)
        t = plus(t, M.v[(W)i * M.c + i]);
    return t;
}
struct EndType {
    Shape nu;
    U weight;
    int left, right, dl, dr;
};
static U parse_residue(const std::string &s) {
    U v = 0;
    for (char c : s)
        v = plus(mul(v, 10), c - '0');
    return v;
}
static void output_matrix(std::ostream &out, const Matrix &M) {
    out << "{\"rows\":" << M.r << ",\"cols\":" << M.c << ",\"values\":";
    array(out, M.v);
    out << '}';
}
