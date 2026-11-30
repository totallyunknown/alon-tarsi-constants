// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
#include <algorithm>
#include <cstdint>
#include <stdexcept>
struct ATReceiverBound {
    uint64_t bytes = 0, box = 0, parents = 0, group = 0;
    int depth = 0;
};
static ATReceiverBound at_receiver_bound(uint64_t nu, uint64_t z, int d, uint64_t g, uint64_t t) {
    if (d < 1 || d > 8 || !t || t > g)
        throw std::runtime_error("receiver bound dimensions");
    auto part = [](uint64_t s, int i) -> int { return i < 8 ? int((s >> (5 * i)) & 31) : 0; };
    uint64_t c = 1;
    for (int i = 0; i < d; i++) {
        int lo = std::max(part(nu, i + 1), i < d - 1 ? part(z, i) : 0);
        int hi = std::min(part(nu, i), i ? part(z, i - 1) : part(nu, i));
        if (hi < lo || c * uint64_t(hi - lo + 1) > 1000000)
            throw std::runtime_error("receiver bound box");
        c *= hi - lo + 1;
    }
    // V and weighted V, exact Binary64 conversion, result, full parent form;
    // fixed-capacity indexed GT arrays and two live states; linear buffers.
    // A 1-MiB per-job margin is explicit. Allocator/BLAS-private/stack RSS is extra.
    uint64_t bytes =
        24 * c * t + 12 * t * t + 4 * g * g + (96 + 16 * uint64_t(d)) * c + 16 * g + 32 * t + 1048576;
    return {bytes, c, g, t, d};
}
