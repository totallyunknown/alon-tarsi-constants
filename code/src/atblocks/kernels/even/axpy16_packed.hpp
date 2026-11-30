// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Global z loop with packed end storage.
#pragma once
#include <cstdint>
#include <cstddef>
#if !defined(AT_AXPY_FORCE_SCALAR) && defined(__aarch64__)
#include <arm_neon.h>
#elif !defined(AT_AXPY_FORCE_SCALAR) && (defined(__AVX512F__) || defined(__AVX2__))
#include <immintrin.h>
#endif

namespace at_axpy16_packed {
// Preconditions: 2 <= p <= 65535, f < p, every source/destination entry < p.
// c=floor(f*2^31/p), q=floor(x*c/2^31). Since x<2^16, q is either
// floor(x*f/p) or one less. Thus 0<=x*f-q*p<2p, and adding y<p needs
// at most two subtractions. All unreduced 32-bit products are <2^32.
struct Scale {
    uint32_t p, f, c;
    Scale(uint32_t modulus, uint32_t factor) : p(modulus), f(factor), c((uint64_t(factor) << 31) / modulus) {}
    uint32_t scalar(uint16_t x, uint32_t y) const {
        uint32_t q = (uint64_t(x) * c) >> 31;
        uint32_t s = uint32_t(x) * f - q * p + y;
        if (s >= p)
            s -= p;
        if (s >= p)
            s -= p;
        return s;
    }
    // Returns the number of entries evaluated by explicit SIMD instructions.
    size_t add(uint16_t *dst, const uint16_t *src, size_t n, bool simd = true) const {
        size_t i = 0;
#if !defined(AT_AXPY_FORCE_SCALAR) && defined(__aarch64__)
        if (simd) {
            auto pp = vdupq_n_u32(p), ff = vdupq_n_u32(f);
            auto cc = vdupq_n_s32(int32_t(c));
            for (; i + 4 <= n; i += 4) {
                auto x = vmovl_u16(vld1_u16(src + i));
                // Positive operands; SQDMULH saturation cannot occur in this range.
                auto q = vreinterpretq_u32_s32(vqdmulhq_s32(vreinterpretq_s32_u32(x), cc));
                auto s = vaddq_u32(vmlsq_u32(vmulq_u32(x, ff), q, pp), vmovl_u16(vld1_u16(dst + i)));
                s = vminq_u32(s, vsubq_u32(s, pp));
                s = vminq_u32(s, vsubq_u32(s, pp));
                vst1_u16(dst + i, vmovn_u32(s));
            }
        }
#elif !defined(AT_AXPY_FORCE_SCALAR) && defined(__AVX512F__)
        if (simd) {
            auto pp = _mm512_set1_epi32(p), ff = _mm512_set1_epi32(f), cc = _mm512_set1_epi32(c);
            for (; i + 16 <= n; i += 16) {
                auto x =
                    _mm512_cvtepu16_epi32(_mm256_loadu_si256(reinterpret_cast<const __m256i *>(src + i)));
                auto even = _mm512_srli_epi64(_mm512_mul_epu32(x, cc), 31);
                auto odd = _mm512_slli_epi64(
                    _mm512_srli_epi64(_mm512_mul_epu32(_mm512_srli_epi64(x, 32), cc), 31), 32);
                auto q = _mm512_or_si512(even, odd);
                auto s = _mm512_add_epi32(
                    _mm512_sub_epi32(_mm512_mullo_epi32(x, ff), _mm512_mullo_epi32(q, pp)),
                    _mm512_cvtepu16_epi32(_mm256_loadu_si256(reinterpret_cast<const __m256i *>(dst + i))));
                s = _mm512_min_epu32(s, _mm512_sub_epi32(s, pp));
                s = _mm512_min_epu32(s, _mm512_sub_epi32(s, pp));
                _mm256_storeu_si256(reinterpret_cast<__m256i *>(dst + i), _mm512_cvtepi32_epi16(s));
            }
        }
#elif !defined(AT_AXPY_FORCE_SCALAR) && defined(__AVX2__)
        if (simd) {
            auto pp = _mm256_set1_epi32(p), ff = _mm256_set1_epi32(f), cc = _mm256_set1_epi32(c);
            for (; i + 8 <= n; i += 8) {
                auto x = _mm256_cvtepu16_epi32(_mm_loadu_si128(reinterpret_cast<const __m128i *>(src + i)));
                auto even = _mm256_srli_epi64(_mm256_mul_epu32(x, cc), 31);
                auto odd = _mm256_slli_epi64(
                    _mm256_srli_epi64(_mm256_mul_epu32(_mm256_srli_epi64(x, 32), cc), 31), 32);
                auto q = _mm256_or_si256(even, odd);
                auto s = _mm256_add_epi32(
                    _mm256_sub_epi32(_mm256_mullo_epi32(x, ff), _mm256_mullo_epi32(q, pp)),
                    _mm256_cvtepu16_epi32(_mm_loadu_si128(reinterpret_cast<const __m128i *>(dst + i))));
                s = _mm256_min_epu32(s, _mm256_sub_epi32(s, pp));
                s = _mm256_min_epu32(s, _mm256_sub_epi32(s, pp));
                _mm_storeu_si128(reinterpret_cast<__m128i *>(dst + i),
                                 _mm_packus_epi32(_mm256_castsi256_si128(s), _mm256_extracti128_si256(s, 1)));
            }
        }
#endif
        size_t vector_entries = i;
        for (; i < n; i++)
            dst[i] = scalar(src[i], dst[i]);
        return vector_entries;
    }
};
static const char *backend() {
#if !defined(AT_AXPY_FORCE_SCALAR) && defined(__aarch64__)
    return "neon-sqdmulh-4";
#elif !defined(AT_AXPY_FORCE_SCALAR) && defined(__AVX512F__)
    return "avx512-16";
#elif !defined(AT_AXPY_FORCE_SCALAR) && defined(__AVX2__)
    return "avx2-8";
#else
    return "scalar";
#endif
}
}  // namespace at_axpy16_packed
