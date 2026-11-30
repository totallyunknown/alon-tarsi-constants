// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Exact two-colour gates via shared ladder transitions and nested powers.
// Included after the unchanged legacy gate for direct finite-field checks.
#include <atomic>
#include <memory>
static int new_gate_mode = 2;  // 0 legacy; 1 cached fixed-weight polynomial; 2 ladders
static bool verify_new_gates = false;
static std::atomic<W> verified_gate_calls{0}, new_gate_calls{0}, gate_transition_rows{0},
    gate_transition_hits{0}, gate_cached_edges{0}, gate_apply_updates{0};
#include "indexed_gate.hpp"
struct GTGateContext {
    Shape nu, zeta;
    int d;
    std::unordered_map<W, std::vector<Pair>> transitions;
    W builds = 0, hits = 0, edges = 0, updates = 0;
    GTGateContext(Shape n, Shape z, int dim) : nu(n), zeta(z), d(dim) {}
    const std::vector<Pair> &row(Shape mu, int dir) {
        W key = W(mu) | (dir > 0 ? W(1) << 63 : 0);
        auto it = transitions.find(key);
        if (it != transitions.end()) {
            hits++;
            return it->second;
        }
        auto value = middle(nu, zeta, mu, d + 1, dir);
        builds++;
        edges += value.size();
        if (edges > entry_limit)
            throw std::runtime_error("gate transition budget");
        return transitions.emplace(key, std::move(value)).first->second;
    }
    Vec apply(const Vec &v, int dir) {
        Vec out;
        for (auto x : v)
            for (auto e : row(x.first, dir)) {
                add(out, e.first, mul(x.second, e.second));
                updates++;
            }
        bound_vector(out);
        return out;
    }
    std::vector<Pair> evaluate(Shape eta, int delta, bool nested) {
        check();
        int a = weight(eta) - weight(zeta), b = weight(nu) - weight(eta);
        if (a < 0 || b < delta)
            throw std::runtime_error("gate ladder weights");
        Vec v{{eta, 1}};
        if (delta)
            v = apply(v, 1);
        a += delta;
        b -= delta;
        int h = std::abs(a - b), limit = std::min(a, b), up = a >= b ? 1 : -1;
        U factor = mul((limit & 1) ? P - 1 : 1, ifact[h]);
        Vec result;
        if (!nested) {
            for (auto x : v)
                add(result, x.first, mul(factor, x.second));
            for (int k = 1; k <= limit; k++) {
                check();
                Vec next = apply(apply(v, up), -up);
                for (auto x : v)
                    add(next, x.first, mul(x.second, number(-(k - 1) * (h + k))));
                v = std::move(next);
                if (v.empty())
                    break;
                factor = minus(0, mul(factor, mul(small_inv[k], small_inv[k + h])));
                for (auto x : v)
                    add(result, x.first, mul(factor, x.second));
                bound_vector(result);
            }
        } else {
            // On effective weight h, D^k U^k = product_{j<k}(DU-j(h+j+1)).
            // Compute U^k v only once, then evaluate the weighted sum by nested D.
            std::vector<Vec> levels;
            std::vector<U> factors;
            levels.push_back(std::move(v));
            factors.push_back(factor);
            for (int k = 1; k <= limit; k++) {
                check();
                Vec next = apply(levels.back(), up);
                if (next.empty())
                    break;
                factor = minus(0, mul(factor, mul(small_inv[k], small_inv[k + h])));
                levels.push_back(std::move(next));
                factors.push_back(factor);
            }
            for (int k = int(levels.size()) - 1; k >= 0; k--) {
                check();
                if (k + 1 < int(levels.size()))
                    result = apply(result, -up);
                for (auto x : levels[k])
                    add(result, x.first, mul(factors[k], x.second));
                bound_vector(result);
            }
        }
        for (int k = 0; k < h; k++)
            result = apply(result, -up);
        return ordered(result);
    }
};
static ATBLOCKS_LOCAL std::unique_ptr<GTGateContext> active_gate_context;
static void reset_gate_context() {
    active_gate_context.reset();
    active_indexed_gate.reset();
}
static const std::vector<Pair> &gate(Shape nu, Shape eta, Shape zeta, int d, int delta) {
    if (new_gate_mode == 0)
        return legacy_gate(nu, eta, zeta, d, delta);
    if (new_gate_mode == 3) {
        auto value = indexed_gate(nu, eta, zeta, d, delta);
        new_gate_calls++;
        if (verify_new_gates) {
            const auto &old = legacy_gate(nu, eta, zeta, d, delta);
            if (old != value)
                throw std::runtime_error("legacy/indexed complete gate disagreement");
            verified_gate_calls++;
        }
        static ATBLOCKS_LOCAL std::vector<Pair> scratch;
        scratch = std::move(value);
        return scratch;
    }
    if (!active_gate_context || active_gate_context->nu != nu || active_gate_context->zeta != zeta ||
        active_gate_context->d != d)
        active_gate_context = std::make_unique<GTGateContext>(nu, zeta, d);
    auto &c = *active_gate_context;
    W builds = c.builds, hits = c.hits, edges = c.edges, updates = c.updates;
    auto value = c.evaluate(eta, delta, new_gate_mode == 2);
    new_gate_calls++;
    gate_transition_rows += c.builds - builds;
    gate_transition_hits += c.hits - hits;
    gate_cached_edges += c.edges - edges;
    gate_apply_updates += c.updates - updates;
    if (verify_new_gates) {
        const auto &old = legacy_gate(nu, eta, zeta, d, delta);
        if (old != value)
            throw std::runtime_error("legacy/new complete gate disagreement");
        verified_gate_calls++;
    }
    static ATBLOCKS_LOCAL std::vector<Pair> scratch;
    scratch = std::move(value);
    return scratch;
}
