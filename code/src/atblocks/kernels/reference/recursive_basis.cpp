// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Exact bounded recursive invariant-basis builder. Input plans contain only
// exact plethysm dimensions and Pieri branching shapes, never GT vectors.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
#include <sys/resource.h>
#ifndef ATBLOCKS_LOCAL
#define ATBLOCKS_LOCAL
#endif
using U = uint32_t;
using W = uint64_t;
using Pair = std::pair<U, U>;
static U P = 2147483647;
static double seconds_limit = 30;
static W entry_limit = 8000000;
static auto started = std::chrono::steady_clock::now();
static double elapsed() {
    return std::chrono::duration<double>(std::chrono::steady_clock::now() - started).count();
}
static void check() {
    if (elapsed() > seconds_limit)
        throw std::runtime_error("time");
#ifdef ATBLOCKS_EXTRA_CHECK
    ATBLOCKS_EXTRA_CHECK();
#endif
}
static U plus(U a, U b) {
    W z = (W)a + b;
    return z >= P ? z - P : z;
}
static U minus(U a, U b) {
    return a >= b ? a - b : (W)a + P - b;
}
static U mul(U a, U b) {
    W z = (W)a * b;
    if (P == 2147483647) {
        z = (z & P) + (z >> 31);
        return z >= P ? z - P : z;
    }
    return z % P;
}
static U power(U a, W e) {
    U v = 1;
    for (; e; e >>= 1, a = mul(a, a))
        if (e & 1)
            v = mul(v, a);
    return v;
}
static U inv(U a) {
    if (!a)
        throw std::runtime_error("zero denominator");
    return power(a, P - 2);
}
static U number(int a) {
    return a >= 0 ? a : P + a;
}
static int part(U x, int i) {
    return i >= 8 ? 0 : (x >> (4 * i)) & 15;
}
static U fact[64], ifact[64], small_inv[128];
static U norm_factor(U nu, U mu, int d) {
    U v = 1;
    for (int i = 0; i < d - 1; i++)
        for (int j = i; j < d - 1; j++) {
            int a = part(nu, i) - i - part(mu, j) + j, b = part(mu, i) - i - part(mu, j) + j;
            if (a < 0 || b < 0)
                throw std::runtime_error("invalid norm row");
            v = mul(v, mul(fact[a], ifact[b]));
        }
    for (int i = 0; i < d; i++)
        for (int j = i + 1; j < d; j++) {
            int a = part(nu, i) - i - part(nu, j) + j - 1, b = part(mu, i) - i - part(nu, j) + j - 1;
            if (a < 0 || b < 0)
                throw std::runtime_error("invalid norm row");
            v = mul(v, mul(fact[a], ifact[b]));
        }
    return v;
}
static ATBLOCKS_LOCAL W fe_edges = 0, swap_entries = 0, fe_apply_updates = 0, bilinear_updates = 0,
                        orthogonal_updates = 0, diag_updates = 0, basis_entries = 0;
static ATBLOCKS_LOCAL W swap_calls = 0, projector_columns = 0, peak_swap = 0;
static void add(std::unordered_map<U, U> &v, U key, U c) {
    if (!c)
        return;
    auto it = v.find(key);
    if (it == v.end())
        v.emplace(key, c);
    else {
        it->second = plus(it->second, c);
        if (!it->second)
            v.erase(it);
    }
}
static std::vector<Pair> ordered(const std::unordered_map<U, U> &m) {
    std::vector<Pair> v(m.begin(), m.end());
    std::sort(v.begin(), v.end());
    return v;
}
static std::vector<Pair> middle(U nu, U eta, U mu, int d, int dir) {
    std::vector<Pair> result;
    for (int i = 0; i < d - 1; i++) {
        if ((dir < 0 && part(mu, i) == 0) || (dir > 0 && part(mu, i) == 15))
            continue;
        U target = dir > 0 ? mu + (1u << (4 * i)) : mu - (1u << (4 * i));
        bool valid = true;
        for (int h = 0; h < d - 1; h++)
            if (part(nu, h) < part(target, h) || part(target, h) < part(nu, h + 1))
                valid = false;
        for (int h = 0; h < d - 2; h++)
            if (part(target, h) < part(eta, h) || part(eta, h) < part(target, h + 1))
                valid = false;
        if (!valid)
            continue;
        int x = part(mu, i) - i;
        U c = dir > 0 ? P - 1 : 1;
        for (int j = 0; j < (dir > 0 ? d : d - 2); j++)
            c = mul(c, number(x - part(dir > 0 ? nu : eta, j) + j));
        for (int j = 0; j < d - 1; j++)
            if (i != j) {
                int v = x - part(mu, j) + j;
                if (!v)
                    throw std::runtime_error("GT denominator");
                c = mul(c, v > 0 ? small_inv[v] : P - small_inv[-v]);
            }
        if (c)
            result.emplace_back(target, c);
    }
    return result;
}
struct Context {
    U nu, eta;
    int d, t;
    std::unordered_map<U, std::vector<Pair>> fe, swaps;
    const std::vector<Pair> &action(U mu) {
        auto it = fe.find(mu);
        if (it != fe.end())
            return it->second;
        std::unordered_map<U, U> result;
        for (auto a : middle(nu, eta, mu, d, 1))
            for (auto b : middle(nu, eta, a.first, d, -1))
                add(result, b.first, mul(a.second, b.second));
        fe_edges += result.size();
        if (fe_edges > entry_limit)
            throw std::runtime_error("FE edge budget");
        return fe.emplace(mu, ordered(result)).first->second;
    }
    const std::vector<Pair> &swap(U mu) {
        auto it = swaps.find(mu);
        if (it != swaps.end())
            return it->second;
        std::unordered_map<U, U> v{{mu, 1}}, result{{mu, (t & 1) ? P - 1 : 1}};
        U factor = (t & 1) ? P - 1 : 1;
        for (int k = 1; k <= t; k++) {
            check();
            std::unordered_map<U, U> next;
            for (auto x : v) {
                for (auto edge : action(x.first)) {
                    add(next, edge.first, mul(x.second, edge.second));
                    fe_apply_updates++;
                }
                add(next, x.first, mul(x.second, number(-(k - 1) * k)));
            }
            v = std::move(next);
            peak_swap = std::max<W>(peak_swap, v.size());
            if (v.empty())
                break;
            factor = minus(0, mul(factor, mul(small_inv[k], small_inv[k])));
            for (auto x : v)
                add(result, x.first, mul(factor, x.second));
        }
        swap_entries += result.size();
        swap_calls++;
        if (swap_entries > entry_limit)
            throw std::runtime_error("swap entry budget");
        return swaps.emplace(mu, ordered(result)).first->second;
    }
};
static ATBLOCKS_LOCAL std::map<std::tuple<U, U, int, int>, Context> contexts;
static const std::vector<Pair> &swap_row(U nu, U eta, U mu, int d, int t) {
    auto key = std::make_tuple(nu, eta, d, t);
    auto it = contexts.find(key);
    if (it == contexts.end())
        it = contexts.emplace(key, Context{nu, eta, d, t, {}, {}}).first;
    return it->second.swap(mu);
}
struct Branch {
    int id, off;
    U factor;
};
struct Node {
    U nu;
    int d, q, D = 0, g = 1;
    std::vector<int> content, child_ids;
    std::vector<Branch> branches;
    std::unordered_map<U, int> where;
    std::vector<U> X, norms, inorms, ambient_norms;
    std::vector<int> pivots;
    double seconds = 0;
};
static std::vector<Node> nodes;
static Node unit;
static Node &get(int id) {
    return id < 0 ? unit : nodes[id];
}
static std::vector<Branch> grandchildren(Node &child, int d) {
    return d == 2 ? std::vector<Branch>{{-1, 0, 1}} : child.branches;
}
static const Branch *find_grand(Node &child, U eta, int d, Branch &dummy) {
    if (d == 2) {
        dummy = {-1, 0, 1};
        return &dummy;
    }
    auto it = child.where.find(eta);
    return it == child.where.end() ? nullptr : &child.branches[it->second];
}
static void build(int id) {
    check();
    Node &n = nodes[id];
    auto begin = elapsed();
    if (n.d == 1) {
        n.D = 1;
        n.X = {1};
        n.norms = {1};
        n.inorms = {1};
        n.ambient_norms = {1};
        n.pivots = {0};
        basis_entries++;
        return;
    }
    for (int cid : n.child_ids) {
        Node &c = nodes[cid];
        U f = norm_factor(n.nu, c.nu, n.d);
        n.where[c.nu] = n.branches.size();
        n.branches.push_back({cid, n.D, f});
        n.D += c.q;
        for (U x : c.norms)
            n.ambient_norms.push_back(mul(f, x));
    }
    if (basis_entries + (W)n.D * n.q > entry_limit)
        throw std::runtime_error("basis entry budget");
    basis_entries += (W)n.D * n.q;
    n.X.resize((W)n.D * n.q);
    for (int i = n.d - 2; i >= 0 && n.content[i] == n.content.back(); i--)
        n.g++;
    if (n.g == 1) {
        if (n.D != n.q)
            throw std::runtime_error("trivial extension dimension");
        for (int i = 0; i < n.D; i++) {
            n.X[(W)i * n.q + i] = 1;
            n.pivots.push_back(i);
        }
        n.norms = n.ambient_norms;
        for (U x : n.norms)
            n.inorms.push_back(inv(x));
        n.seconds = elapsed() - begin;
        return;
    }
    U ig = inv(n.g), mult = mul(n.g - 1, ig);
    std::vector<U> diagonal(n.D, ig);
    for (auto br : n.branches) {
        Node &c = nodes[br.id];
        for (auto gr : grandchildren(c, n.d)) {
            Node &h = get(gr.id);
            U coef = 0;
            for (auto x : swap_row(n.nu, h.nu, c.nu, n.d, n.content.back()))
                if (x.first == c.nu)
                    coef = x.second;
            coef = mul(coef, mul(gr.factor, mult));
            for (int a = 0; a < c.q; a++) {
                U sum = 0;
                for (int k = 0; k < h.q; k++) {
                    U x = c.X[(W)(gr.off + k) * c.q + a];
                    sum = plus(sum, mul(mul(x, x), h.norms[k]));
                    diag_updates++;
                }
                diagonal[br.off + a] = plus(diagonal[br.off + a], mul(coef, mul(c.inorms[a], sum)));
            }
        }
    }
    U trace = 0;
    for (U x : diagonal)
        trace = plus(trace, x);
    if (trace != (U)n.q)
        throw std::runtime_error("projector trace");
    for (int column = 0; column < n.q; column++) {
        check();
        int pivot = 0;
        while (pivot < n.D && !diagonal[pivot])
            pivot++;
        if (pivot == n.D)
            throw std::runtime_error("bad prime or projector rank");
        Branch sb{};
        for (auto br : n.branches)
            if (br.off <= pivot && pivot < br.off + nodes[br.id].q) {
                sb = br;
                break;
            }
        Node &source = nodes[sb.id];
        int a = pivot - sb.off;
        std::vector<U> v(n.D);
        v[pivot] = ig;
        for (auto sg : grandchildren(source, n.d)) {
            Node &h = get(sg.id);
            std::vector<U> u(h.q);
            bool nonzero = false;
            for (int c = 0; c < h.q; c++) {
                u[c] = mul(source.X[(W)(sg.off + c) * source.q + a], h.norms[c]);
                nonzero |= u[c] != 0;
            }
            if (!nonzero)
                continue;
            for (auto sw : swap_row(n.nu, h.nu, source.nu, n.d, n.content.back())) {
                auto it = n.where.find(sw.first);
                if (it == n.where.end())
                    continue;
                auto tb = n.branches[it->second];
                Node &target = nodes[tb.id];
                Branch dummy;
                auto tg = find_grand(target, h.nu, n.d, dummy);
                if (!tg)
                    continue;
                U scalar = mul(mult, mul(sw.second, tg->factor));
                for (int i = 0; i < target.q; i++) {
                    U value = 0;
                    for (int c = 0; c < h.q; c++) {
                        value = plus(value, mul(target.X[(W)(tg->off + c) * target.q + i], u[c]));
                        bilinear_updates++;
                    }
                    v[tb.off + i] = plus(v[tb.off + i], mul(scalar, mul(target.inorms[i], value)));
                }
            }
        }
        projector_columns++;
        for (int j = 0; j < column; j++) {
            U scale = mul(n.X[(W)pivot * n.q + j], mul(n.ambient_norms[pivot], n.inorms[j]));
            if (scale)
                for (int i = 0; i < n.D; i++) {
                    v[i] = minus(v[i], mul(scale, n.X[(W)i * n.q + j]));
                    orthogonal_updates++;
                }
        }
        if (v[pivot] != diagonal[pivot])
            throw std::runtime_error("projector pivot identity");
        U norm = mul(n.ambient_norms[pivot], v[pivot]), inorm = inv(norm);
        n.norms.push_back(norm);
        n.inorms.push_back(inorm);
        n.pivots.push_back(pivot);
        for (int i = 0; i < n.D; i++) {
            n.X[(W)i * n.q + column] = v[i];
            diagonal[i] = minus(diagonal[i], mul(mul(v[i], v[i]), mul(n.ambient_norms[i], inorm)));
        }
    }
    for (U x : diagonal)
        if (x)
            throw std::runtime_error("nonzero projector residual");
    n.seconds = elapsed() - begin;
}
template <class T> static void array(std::ostream &o, const std::vector<T> &v) {
    o << '[';
    for (size_t i = 0; i < v.size(); i++) {
        if (i)
            o << ',';
        o << v[i];
    }
    o << ']';
}
