// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Plethysms h_a[h_b] in a rectangle by Newton's recurrence on beta sets, Pieri predecessors (see plethysm.h).
#include "laws/plethysm.h"

namespace plethysm {
namespace {
Coefficient checkedMul(Coefficient a, Coefficient b) {
    Coefficient r;
    if (__builtin_mul_overflow(a, b, &r))
        throw std::runtime_error("plethysm: integer overflow");
    return r;
}
Coefficient checkedAdd(Coefficient a, Coefficient b) {
    Coefficient r;
    if (__builtin_add_overflow(a, b, &r))
        throw std::runtime_error("plethysm: integer overflow");
    return r;
}
Coefficient toCoefficient(const mpz_class &z) {
    if (!z.fits_slong_p())
        throw std::runtime_error("plethysm: coefficient exceeds 64 bits");
    return (Coefficient)z.get_si();
}
}  // namespace

Rectangle::Rectangle(int h, int w) : height(h), width(w), top(h + w - 1) {
    if (top >= 32 || h < 0 || w < 0)
        throw std::runtime_error("plethysm: rectangle too large for 32-bit beta sets");
}

BetaVector Rectangle::powerSum(const BetaVector &v, int length) const {
    BetaVector result;
    for (auto &kv : v) {
        uint32_t beta = kv.first;
        for (uint32_t rest = beta; rest; rest &= rest - 1) {
            int x = __builtin_ctz(rest), y = x + length;
            if (y > top || (beta >> y & 1))
                continue;
            uint32_t between = (uint32_t)(((1ull << y) - 1) & ~((1ull << (x + 1)) - 1));
            int sign = (__builtin_popcount(beta & between) & 1) ? -1 : 1;
            uint32_t moved = (beta & ~(1u << x)) | (1u << y);
            Coefficient &slot = result[moved];
            slot = checkedAdd(slot, sign > 0 ? kv.second : -kv.second);
        }
    }
    for (auto it = result.begin(); it != result.end();)
        it = it->second == 0 ? result.erase(it) : std::next(it);
    return result;
}

BetaVector symmetricPower(const Rectangle &ring, int outer, int inner, const BetaVector *initial) {
    mpz_class scale = fact(inner);
    std::vector<std::pair<Partition, Coefficient>> terms;  // rho |- inner with inner! / z_rho
    for (const Partition &rho : partitions(inner, inner)) {
        mpz_class c = centralizer(rho);
        if (scale % c != 0)
            throw std::runtime_error("plethysm: centralizer does not divide inner!");
        terms.push_back({rho, toCoefficient(scale / c)});
    }
    std::vector<BetaVector> values;
    values.push_back(initial ? *initial : BetaVector{{ring.empty(), 1}});
    for (int degree = 1; degree <= outer; degree++) {
        BetaVector acc;
        for (int length = 1; length <= degree; length++)
            for (auto &term : terms) {
                BetaVector v = values[degree - length];
                for (int part : term.first) {
                    v = ring.powerSum(v, length * part);
                    if (v.empty())
                        break;
                }
                for (auto &kv : v) {
                    Coefficient &slot = acc[kv.first];
                    slot = checkedAdd(slot, checkedMul(term.second, kv.second));
                }
            }
        Coefficient divisor = checkedMul(degree, toCoefficient(scale));
        BetaVector value;
        for (auto &kv : acc) {
            if (kv.second == 0)
                continue;
            if (kv.second % divisor != 0)
                throw std::runtime_error("plethysm: Newton division not exact");
            Coefficient c = kv.second / divisor;
            if (c <= 0)
                throw std::runtime_error("plethysm: negative Schur coefficient");
            value[kv.first] = c;
        }
        values.push_back(std::move(value));
    }
    return values.back();
}

Partition fromBeta(uint32_t beta, int height) {
    std::vector<int> z;
    for (int x = 0; x < 32; x++)
        if (beta >> x & 1)
            z.push_back(x);
    if ((int)z.size() != height)
        throw std::runtime_error("plethysm: beta set of wrong size");
    Partition nu;
    for (int i = 0; i < height; i++) {
        int x = z[height - 1 - i] - height + 1 + i;
        if (x > 0)
            nu.push_back(x);
    }
    return nu;
}

uint32_t toBeta(const Partition &nu, int height) {
    if ((int)nu.size() > height)
        throw std::runtime_error("plethysm: partition longer than the rectangle");
    uint32_t beta = 0;
    for (int i = 0; i < height; i++)
        beta |= 1u << ((i < (int)nu.size() ? nu[i] : 0) + height - 1 - i);
    return beta;
}

std::map<Partition, Coefficient> expand(int outer, int inner, int height, int width) {
    Rectangle ring(height, width);
    std::map<Partition, Coefficient> out;
    for (auto &kv : symmetricPower(ring, outer, inner))
        out[fromBeta(kv.first, height)] = kv.second;
    return out;
}

const std::vector<Partition> &pieriPredecessors(const Partition &mu, int strip) {
    static std::map<std::pair<Partition, int>, std::vector<Partition>> cache;
    auto key = std::make_pair(mu, strip);
    auto it = cache.find(key);
    if (it != cache.end())
        return it->second;
    Partition pad = mu;
    pad.push_back(0);
    int total = partitionSize(mu);
    std::vector<Partition> result;
    Partition row;
    // row i of lambda lies between mu_(i+1) and mu_i (interlacing); the rest must stay reachable
    std::function<void(size_t, int)> visit = [&](size_t i, int left) {
        if (i == mu.size()) {
            if (left == 0) {
                Partition p;
                for (int x : row)
                    if (x)
                        p.push_back(x);
                result.push_back(p);
            }
            return;
        }
        int lo = pad[i + 1], hi = pad[i], minrest = 0, maxrest = 0;
        for (size_t j = i + 2; j < pad.size(); j++)
            minrest += pad[j];
        for (size_t j = i + 1; j + 1 < pad.size(); j++)
            maxrest += pad[j];
        for (int x = std::max(lo, left - maxrest); x <= std::min(hi, left - minrest); x++) {
            row.push_back(x);
            visit(i + 1, left - x);
            row.pop_back();
        }
    };
    visit(0, total - strip);
    return cache.emplace(key, std::move(result)).first->second;
}

std::string coefficientText(Coefficient v) {
    if (v == 0)
        return "0";
    bool neg = v < 0;
    unsigned __int128 u = neg ? -(unsigned __int128)v : (unsigned __int128)v;
    std::string s;
    while (u) {
        s += char('0' + (int)(u % 10));
        u /= 10;
    }
    if (neg)
        s += '-';
    return std::string(s.rbegin(), s.rend());
}
}  // namespace plethysm
