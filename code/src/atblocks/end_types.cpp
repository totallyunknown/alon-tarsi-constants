// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Multiplicities, end types, weights and shape codes of the atblocks plans (see end_types.h).
#include "atblocks/end_types.h"

namespace atblocks {
const std::map<Part, Big> &Multiplicities::of(const std::vector<int> &content) {
    auto it = cache_.find(content);
    if (it != cache_.end())
        return it->second;
    std::map<Part, Big> out;
    if (content.empty())
        out[Part()] = 1;
    else {
        plethysm::Rectangle ring((int)content.size(), width_);
        plethysm::BetaVector v;
        bool first = true;
        for (size_t i = 0; i < content.size();) {
            size_t j = i;
            while (j < content.size() && content[j] == content[i])
                j++;
            v = plethysm::symmetricPower(ring, (int)(j - i), content[i], first ? nullptr : &v);
            first = false;
            i = j;
        }
        for (auto &kv : v)
            out[plethysm::fromBeta(kv.first, ring.height)] = kv.second;
    }
    return cache_.emplace(content, std::move(out)).first->second;
}

int64_t Multiplicities::get(const Part &nu, const std::vector<int> &content) {
    auto &m = of(content);
    auto it = m.find(nu);
    return it == m.end() ? 0 : (int64_t)it->second;
}

std::vector<EndType> blockTypes(int a, int b, int m) {
    plethysm::Rectangle ring(b, m);
    plethysm::BetaVector pa = plethysm::symmetricPower(ring, a, b), pb = plethysm::symmetricPower(ring, b, a);
    std::vector<EndType> out;
    for (auto &kv : pa) {
        Part nu = plethysm::fromBeta(kv.first, b);
        auto it = pb.find(kv.first);
        if ((int)nu.size() > a || it == pb.end() || it->second == 0)
            continue;
        out.push_back({nu, kv.second, it->second});
    }
    std::sort(out.begin(), out.end(), [](const EndType &x, const EndType &y) { return y.nu < x.nu; });
    return out;
}

mpz_class endWeight(const Part &nu, int m) {
    return glDimension(conjugate(nu), m);
}

mpz_class endWeightHookContent(const Part &nu, int m) {
    return glDimensionHookContent(conjugate(nu), m);
}

uint64_t pack(const Part &nu, int bits) {
    if ((int)nu.size() * bits > 64)
        throw std::runtime_error("atblocks: partition too long to pack");
    uint64_t code = 0;
    for (size_t i = 0; i < nu.size(); i++) {
        if (nu[i] >= (1 << bits))
            throw std::runtime_error("atblocks: part too large to pack");
        code |= (uint64_t)nu[i] << (bits * i);
    }
    return code;
}

Part unpack(uint64_t code, int bits) {
    Part nu;
    while (code) {
        nu.push_back((int)(code & ((1u << bits) - 1)));
        code >>= bits;
    }
    return nu;
}
}  // namespace atblocks
