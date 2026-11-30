// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Hodge pairs are independent within one depth. All map keys are inserted
// before workers start, and a node has exactly one checked partner.
// For even m the reverse pairing is the transpose: child Weyl denominators
// and (-1)^weight are invariant under complement. No basis is needed after
// its unique pair has been evaluated; parent pairs only read the child J.
static W hodge_pair_count = 0, hodge_reverse_copies = 0, hodge_released_entries = 0, hodge_workspace_peak = 0;
static std::atomic<W> hodge_dense_terms{0};
static W hodge_verified_entries = 0;
static double hodge_parallel_seconds = 0;
static void prepare_hodge_parallel(const std::vector<EndType> &types, int n, int threads) {
    const int m = n - 1;
    double begin = elapsed();
    phase = 4;
    if (m % 2 || !pairings.empty())
        throw std::runtime_error("parallel Hodge initial state");
    std::map<std::tuple<int, int, int>, Matrix> reference;
    if (std::getenv("AT_ODD_VERIFY_HODGE")) {
        for (const auto &t : types) {
            pairing(t.left, t.dl, m);
            const Node &R = nodes[t.right];
            const Node &D = nodes[t.dr];
            for (auto br : R.branches)
                pairing(br.id, D.branches.at(D.where.at(complement(nodes[br.id].nu, nodes[br.id].d, m))).id,
                        m);
        }
        reference = std::move(pairings);
        pairings.clear();
        pairing_entries = 0;
    }
    std::set<std::pair<int, int>> demanded;
    std::map<int, int> partner;
    std::function<void(int, int)> demand = [&](int l, int r) {
        if (l > r)
            std::swap(l, r);
        if (!demanded.emplace(l, r).second)
            return;
        const Node &L = nodes[l];
        const Node &R = nodes[r];
        if (L.d != R.d || L.q != R.q || complement(L.nu, L.d, m) != R.nu)
            throw std::runtime_error("parallel Hodge endpoints");
        for (auto edge : {std::make_pair(l, r), std::make_pair(r, l)}) {
            auto old = partner.emplace(edge.first, edge.second);
            if (!old.second && old.first->second != edge.second)
                throw std::runtime_error("multiple Hodge partners");
        }
        for (auto lb : L.branches) {
            auto rb = R.where.find(complement(nodes[lb.id].nu, nodes[lb.id].d, m));
            if (rb == R.where.end())
                throw std::runtime_error("parallel Hodge missing child");
            demand(lb.id, R.branches[rb->second].id);
        }
    };
    for (const auto &t : types) {
        demand(t.left, t.dl);
        const Node &R = nodes[t.right];
        const Node &D = nodes[t.dr];
        for (auto br : R.branches) {
            auto it = D.where.find(complement(nodes[br.id].nu, nodes[br.id].d, m));
            if (it == D.where.end())
                throw std::runtime_error("parallel Hodge end child");
            demand(br.id, D.branches[it->second].id);
        }
    }
    std::vector<std::pair<int, int>> pairs(demanded.begin(), demanded.end());
    std::vector<W> payload(pairs.size()), cost(pairs.size()), released(pairs.size());
    for (int i = 0; i < int(pairs.size()); i++) {
        auto [l, r] = pairs[i];
        const Node &L = nodes[l];
        W q = L.q, peak = 0;
        for (auto br : L.branches) {
            W k = nodes[br.id].q;
            // J plus A,B,middle remain live across the larger of the two products.
            peak = std::max(peak, 4 * q * q + 12 * k * q +
                                      std::max(dense_payload(k, q, k), dense_payload(q, q, k)));
            cost[i] += k * k * q + k * q * q;
        }
        payload[i] = std::max(peak, 8 * q * q);
        if (payload[i] > workspace_limit)
            throw std::runtime_error("single Hodge workspace budget");
        pairings.emplace(std::make_tuple(l, r, m), Matrix{});
        if (l != r)
            pairings.emplace(std::make_tuple(r, l, m), Matrix{});
    }
    hodge_pair_count = pairs.size();
    auto body = [&](int index) {
        auto [l, r] = pairs[index];
        Node &L = nodes[l];
        Node &R = nodes[r];
        if (L.X.size() != W(L.D) * L.q || R.X.size() != W(R.D) * R.q)
            throw std::runtime_error("parallel Hodge retired basis");
        Matrix J(L.q, R.q);
        if (L.d == 1)
            J.v[0] = 1;
        else
            for (auto lb : L.branches) {
                check();
                const Node &child = nodes[lb.id];
                auto rb = R.branches.at(R.where.at(complement(child.nu, child.d, m)));
                const Node &other = nodes[rb.id];
                const Matrix &lower = pairings.at({lb.id, rb.id, m});
                if (lower.r != child.q || lower.c != other.q || lower.v.size() != W(child.q) * other.q)
                    throw std::runtime_error("parallel Hodge dependency not ready");
                Matrix A(child.q, L.q), B(other.q, R.q);
                std::copy_n(L.X.begin() + W(lb.off) * L.q, A.v.size(), A.v.begin());
                std::copy_n(R.X.begin() + W(rb.off) * R.q, B.v.size(), B.v.begin());
                auto middle = multiply(lower, B);
                auto term = dense(A.v.data(), middle.v.data(), L.q, R.q, child.q, true);
                U den = 1;
                for (int i = 0; i < child.d; i++)
                    for (int j = i + 1; j < child.d; j++)
                        den = mul(den, part(child.nu, i) - i - part(child.nu, j) + j);
                U f = mul((weight(child.nu) & 1) ? P - 1 : 1, inv(den));
                for (W k = 0; k < J.v.size(); k++)
                    J.v[k] = plus(J.v[k], mul(f, term[k]));
                hodge_dense_terms += W(child.q) * other.q * R.q + W(L.q) * R.q * child.q;
            }
        if (l != r)
            pairings.at({r, l, m}) = transpose(J);
        pairings.at({l, r, m}) = std::move(J);
        released[index] = L.X.size();
        std::vector<U>().swap(L.X);
        if (l != r) {
            released[index] += R.X.size();
            std::vector<U>().swap(R.X);
        }
    };
    for (int depth = 1; depth <= n / 2; depth++) {
        std::vector<int> jobs;
        for (int i = 0; i < int(pairs.size()); i++)
            if (nodes[pairs[i].first].d == depth)
                jobs.push_back(i);
        std::stable_sort(jobs.begin(), jobs.end(), [&](int i, int j) { return cost[i] > cost[j]; });
        size_t next = 0;
        W reserved = 0;
        std::mutex mutex;
        std::condition_variable changed;
        bool failed = false;
        std::string reason;
        auto worker = [&]() {
            for (;;) {
                int id;
                W bytes;
                {
                    std::unique_lock<std::mutex> lock(mutex);
                    if (failed || next == jobs.size())
                        break;
                    id = jobs[next++];
                    bytes = payload[id];
                    changed.wait(lock, [&]() { return failed || bytes <= workspace_limit - reserved; });
                    if (failed)
                        break;
                    reserved += bytes;
                    hodge_workspace_peak = std::max(hodge_workspace_peak, reserved);
                }
                reset_work();
                try {
                    check();
                    body(id);
                } catch (const std::exception &e) {
                    std::lock_guard<std::mutex> lock(mutex);
                    if (reason.empty())
                        reason = e.what();
                    failed = true;
                }
                reset_work();
                {
                    std::lock_guard<std::mutex> lock(mutex);
                    reserved -= bytes;
                }
                changed.notify_all();
            }
        };
        std::vector<std::thread> pool;
        for (int i = 0; i < std::min<int>(threads, jobs.size()); i++)
            pool.emplace_back(worker);
        for (auto &t : pool)
            t.join();
        if (!reason.empty())
            throw std::runtime_error(reason);
    }
    pairing_entries = 0;
    for (const auto &p : pairings)
        pairing_entries += p.second.v.size();
    for (const auto &item : reference) {
        const auto &got = pairings.at(item.first);
        const auto &want = item.second;
        if (got.r != want.r || got.c != want.c || got.v != want.v)
            throw std::runtime_error("parallel Hodge versus legacy matrix");
        hodge_verified_entries += want.v.size();
    }
    if (pairing_entries > entry_limit)
        throw std::runtime_error("parallel Hodge entry budget");
    for (W v : released)
        hodge_released_entries += v;
    released_basis_entries += hodge_released_entries;
    for (auto p : pairs)
        hodge_reverse_copies += p.first != p.second;
    hodge_parallel_seconds = elapsed() - begin;
}
