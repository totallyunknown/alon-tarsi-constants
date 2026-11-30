// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// The interlacing middle row is a Cartesian box. Use its mixed-radix index
// for transition lookup and accumulation, retaining only nonzero states.
// Same exact nested ladder polynomial as; no new mathematical identity.
struct IndexedGateContext {
    using Edge = std::pair<int, U>;
    using State = std::vector<Edge>;
    Shape nu, zeta, base = 0;
    int d, count = 1;
    int low[8], width[8], stride[8];
    struct Range {
        int first = -1, last = 0;
    };
    std::vector<Range> ranges;
    std::vector<Edge> edges;
    std::vector<U> accumulator;
    std::vector<unsigned> stamp;
    unsigned generation = 0;
    std::vector<int> touched;
    W builds = 0, hits = 0, edge_count = 0, updates = 0;
    IndexedGateContext(Shape n, Shape z, int dim) : nu(n), zeta(z), d(dim) {
        if (d < 1 || d > 8)
            throw std::runtime_error("indexed gate dimension");
        for (int i = 0; i < d; i++) {
            low[i] = std::max(part(nu, i + 1), i < d - 1 ? part(zeta, i) : 0);
            int high = std::min(part(nu, i), i ? part(zeta, i - 1) : part(nu, i));
            width[i] = high - low[i] + 1;
            stride[i] = count;
            if (width[i] < 1 || W(count) * width[i] > 1000000)
                throw std::runtime_error("indexed gate box budget");
            count *= width[i];
            base |= Shape(low[i]) << (5 * i);
        }
        ranges.resize(2 * count);
        accumulator.resize(count);
        stamp.resize(count);
    }
    int index(Shape mu) const {
        int value = 0;
        for (int i = 0; i < d; i++) {
            int digit = part(mu, i) - low[i];
            if (digit < 0 || digit >= width[i])
                throw std::runtime_error("indexed gate interlacing");
            value += stride[i] * digit;
        }
        return value;
    }
    Shape shape(int id) const {
        Shape mu = base;
        for (int i = d - 1; i >= 0; i--) {
            int digit = id / stride[i];
            id %= stride[i];
            mu += Shape(digit) << (5 * i);
        }
        return mu;
    }
    Range row(int id, int dir) {
        Range &r = ranges[2 * id + (dir > 0)];
        if (r.first >= 0) {
            hits++;
            return r;
        }
        auto value = middle(nu, zeta, shape(id), d + 1, dir);
        r.first = edges.size();
        for (auto e : value)
            edges.emplace_back(index(e.first), e.second);
        r.last = edges.size();
        builds++;
        edge_count += value.size();
        if (edge_count > entry_limit)
            throw std::runtime_error("indexed gate transition budget");
        return r;
    }
    void begin() {
        touched.clear();
        if (++generation == 0) {
            std::fill(stamp.begin(), stamp.end(), 0);
            generation = 1;
        }
    }
    void add_index(int id, U value) {
        if (!value)
            return;
        if (stamp[id] != generation) {
            stamp[id] = generation;
            accumulator[id] = value;
            touched.push_back(id);
        } else
            accumulator[id] = plus(accumulator[id], value);
    }
    State finish() {
        State out;
        out.reserve(touched.size());
        for (int id : touched)
            if (accumulator[id])
                out.emplace_back(id, accumulator[id]);
        return out;
    }
    State apply(const State &input, int dir) {
        begin();
        for (auto x : input) {
            auto r = row(x.first, dir);
            for (int i = r.first; i < r.last; i++) {
                auto e = edges[i];
                add_index(e.first, mul(x.second, e.second));
                updates++;
            }
        }
        return finish();
    }
    State combine(const State &a, const State &b, U factor) {
        begin();
        for (auto x : a)
            add_index(x.first, x.second);
        for (auto x : b)
            add_index(x.first, mul(factor, x.second));
        return finish();
    }
    std::vector<Pair> evaluate(Shape eta, int delta) {
        check();
        int a = weight(eta) - weight(zeta), b = weight(nu) - weight(eta);
        if (a < 0 || b < delta)
            throw std::runtime_error("indexed gate weights");
        State v{{index(eta), 1}};
        if (delta)
            v = apply(v, 1);
        a += delta;
        b -= delta;
        int h = std::abs(a - b), limit = std::min(a, b), up = a >= b ? 1 : -1;
        U factor = mul((limit & 1) ? P - 1 : 1, ifact[h]);
        std::vector<State> levels;
        std::vector<U> factors;
        levels.push_back(std::move(v));
        factors.push_back(factor);
        for (int k = 1; k <= limit; k++) {
            check();
            State next = apply(levels.back(), up);
            if (next.empty())
                break;
            factor = minus(0, mul(factor, mul(small_inv[k], small_inv[k + h])));
            levels.push_back(std::move(next));
            factors.push_back(factor);
        }
        State result;
        for (int k = int(levels.size()) - 1; k >= 0; k--) {
            check();
            if (k + 1 < int(levels.size()))
                result = apply(result, -up);
            result = combine(result, levels[k], factors[k]);
        }
        for (int k = 0; k < h; k++)
            result = apply(result, -up);
        std::vector<Pair> answer;
        answer.reserve(result.size());
        for (auto x : result)
            answer.emplace_back(shape(x.first), x.second);
        std::sort(answer.begin(), answer.end());
        return answer;
    }
};
static ATBLOCKS_LOCAL std::unique_ptr<IndexedGateContext> active_indexed_gate;
static std::atomic<W> indexed_gate_calls{0}, indexed_gate_contexts{0}, indexed_gate_box_peak{0};
static std::vector<Pair> indexed_gate(Shape nu, Shape eta, Shape zeta, int d, int delta) {
    if (!active_indexed_gate || active_indexed_gate->nu != nu || active_indexed_gate->zeta != zeta ||
        active_indexed_gate->d != d) {
        active_indexed_gate = std::make_unique<IndexedGateContext>(nu, zeta, d);
        indexed_gate_contexts++;
        W value = active_indexed_gate->count, old = indexed_gate_box_peak.load();
        while (old < value && !indexed_gate_box_peak.compare_exchange_weak(old, value)) {
        }
    }
    auto &c = *active_indexed_gate;
    W builds = c.builds, hits = c.hits, edges = c.edge_count, updates = c.updates;
    auto value = c.evaluate(eta, delta);
    indexed_gate_calls++;
    gate_transition_rows += c.builds - builds;
    gate_transition_hits += c.hits - hits;
    gate_cached_edges += c.edge_count - edges;
    gate_apply_updates += c.updates - updates;
    return value;
}
