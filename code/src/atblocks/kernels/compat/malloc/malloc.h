// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Linux adapter for allocator telemetry and explicit reclamation only.
#include <cstddef>
#include <malloc.h>
struct malloc_statistics_t {
    std::size_t size_in_use = 0;
    std::size_t size_allocated = 0;
};
inline void malloc_zone_statistics(void*, malloc_statistics_t* stats) {
    const auto info = mallinfo2();
    stats->size_in_use = info.uordblks + info.hblkhd;
    stats->size_allocated = info.arena + info.hblkhd;
}
inline std::size_t malloc_zone_pressure_relief(void*, std::size_t) {
    malloc_trim(0);
    // glibc reports success, not reclaimed bytes. Do not invent a byte count.
    return 0;
}
