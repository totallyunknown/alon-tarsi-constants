// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
#include <cstdint>
// Why the atblocks kernels are exact although they call binary64 BLAS.
//
// 1. Every kernel computes modulo a prime p. Each BLAS call multiplies two matrices whose entries are
//    NONNEGATIVE INTEGERS below known bounds Ba, Bb, with inner dimension k. If k * Ba * Bb < 2^53, every
//    product and every partial sum of a dot product is an integer below 2^53, hence exactly representable in
//    binary64, and every IEEE-754 binary64 multiply, add or fused multiply-add of such values is exact. The
//    result does not depend on the summation order or blocking of the BLAS implementation.
//
// 2. The bounds, as checked at run time by the kernels before each call:
//    - reference kernel, 31-bit fields (reference/local_rows.cpp, dense()): residues < 2^31 are split into
//      16-bit limbs a = al + 2^16 ah (al < 2^16, ah < 2^15) and multiplied as three products (low, high and
//      the sums al + ah <= 98302, Karatsuba). The guard is k * 98302^2 < 2^53, i.e. k <= 932105. The middle
//      limb is s - l - h; the kernel rejects any non-integer result and s < l + h.
//    - odd and even kernels, fields 58957 < p < 65536 (even/stream_wino_leaf.hpp, compact_memory.hpp,
//      direct_form.hpp, tiled_gram.hpp, square_gram.hpp, tower/local_rows.cpp): one product with
//      k <= (2^53 - 1) / (p - 1)^2 (at least 2097280 for every admitted p), otherwise the kernel falls back
//      to scalar modular arithmetic; symmetric updates (even/sym_update.hpp) need 2 b (p - 1)^2 < 2^53 with
//      b <= 256.
//    - Winograd products (even/stream_wino.hpp) form their seven-product sums modulo p in integer arithmetic;
//      only the leaves call BLAS, under the bound above.
//    Every result is converted back with a check that it is an integer in range, then reduced modulo p.
//
// 3. What the argument assumes: IEEE-754 binary64 arithmetic without fast-math (the kernels are compiled
//    without -ffast-math and without -mcpu=native, cmake/atblocks_kernels.cmake), and a BLAS whose dgemm and
//    dsyrk compute each entry as a sum of the products of the given entries (no Strassen-type recombination
//    of the input entries, no reduced-precision GPU arithmetic). Accelerate and OpenBLAS do so.
//
// 4. Cross-check: every kernel is also built without BLAS (atblocks-*-noblas, the kernels' own scalar
//    modular code paths); `atblocks run N --no-blas` gives the same traces and values.
namespace atblocks {
// reference kernel limb bound: largest inner dimension of an exact three-product BLAS call
constexpr uint64_t kReferenceDigitSum = 98302;  // (2^16 - 1) + (2^15 - 1)
constexpr uint64_t kReferenceMaxInner = ((uint64_t(1) << 53) - 1) / (kReferenceDigitSum * kReferenceDigitSum);
static_assert(kReferenceMaxInner == 932105, "reference kernel BLAS bound");
// optimized kernels: largest inner dimension of an exact single BLAS product for p < 65536
constexpr uint64_t kSmallFieldMaxInner = ((uint64_t(1) << 53) - 1) / (uint64_t(65534) * 65534);
static_assert(kSmallFieldMaxInner == 2097280, "optimized kernel BLAS bound");
}  // namespace atblocks
