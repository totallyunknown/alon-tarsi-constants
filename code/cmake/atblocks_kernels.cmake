# Copyright (c) 2026 Nils Juenemann
# SPDX-License-Identifier: CC-BY-4.0
# The three native atblocks kernels (src/atblocks/kernels). Each
# is one translation unit (main.cpp includes its layers) and its own executable, started by the driver `atblocks`:
#   reference  reference/main.cpp   n = 3..14, 31-bit fields
#   odd        odd/main.cpp         odd n, folded tower (tower/), fields 58957 < p < 65536
#   even       even/main.cpp        even n, Jackson restriction of the tower (tower/ with the basis panel)
#
# Flags: -O3 -std=c++17 -DATROWS_BLAS -pthread, Accelerate on macOS,
# OpenBLAS (+ libcrypto for the even kernel's cache hashes) elsewhere. No -mcpu=native and never fast-math:
# the kernels use binary64 BLAS for bounded exact integer dot products (src/atblocks/exactness.h).
set(ATB_KERNEL_ROOT ${CMAKE_SOURCE_DIR}/src/atblocks/kernels)
set(ATB_KERNELS reference odd even)

# Basis-cache key of the even kernel: SHA-256 over the relative path and text of every file of its source
# closure (tower/ and even/), in sorted order. It only names cache files of AT_BASIS_CACHE_DIRECTORY.
file(GLOB_RECURSE ATB_EVEN_FILES RELATIVE ${ATB_KERNEL_ROOT} ${ATB_KERNEL_ROOT}/even/* ${ATB_KERNEL_ROOT}/tower/*)
list(SORT ATB_EVEN_FILES)
set(ATB_EVEN_CLOSURE "")
foreach(f IN LISTS ATB_EVEN_FILES)
  file(READ ${ATB_KERNEL_ROOT}/${f} text)
  string(APPEND ATB_EVEN_CLOSURE "${f}${text}")
endforeach()
string(SHA256 ATB_EVEN_DIGEST "${ATB_EVEN_CLOSURE}")

if(APPLE)
  find_library(ATB_ACCELERATE Accelerate REQUIRED)
  set(ATB_BLAS ${ATB_ACCELERATE})
  set(ATB_CRYPTO "")
else()
  find_library(ATB_OPENBLAS openblas REQUIRED)
  find_library(ATB_LIBCRYPTO crypto REQUIRED)
  set(ATB_BLAS ${ATB_OPENBLAS})
  set(ATB_CRYPTO ${ATB_LIBCRYPTO})
endif()

# atblocks-KIND uses BLAS (ATROWS_BLAS); atblocks-KIND-noblas is the cross-check without floating point, with
# the kernels' own scalar modular products (atblocks run N --no-blas). The even kernel without BLAS still
# links Accelerate (or libcrypto) for its basis-cache hashes, not for arithmetic.
foreach(kind IN LISTS ATB_KERNELS)
  foreach(variant blas noblas)
    if(variant STREQUAL "blas")
      set(target atblocks-${kind})
    else()
      set(target atblocks-${kind}-noblas)
    endif()
    add_executable(${target} ${ATB_KERNEL_ROOT}/${kind}/main.cpp)
    # exactly these flags, no machine-specific options
    set_property(TARGET ${target} PROPERTY COMPILE_OPTIONS -Wno-deprecated-declarations)
    if(variant STREQUAL "blas")
      target_compile_definitions(${target} PRIVATE ATROWS_BLAS)
    endif()
    if(kind STREQUAL "even")
      target_compile_definitions(${target} PRIVATE AT_BASIS_CACHE_BUILD="${ATB_EVEN_DIGEST}")
    endif()
    if(NOT APPLE)
      target_include_directories(${target} PRIVATE ${ATB_KERNEL_ROOT}/compat)
    endif()
    if(variant STREQUAL "blas" OR kind STREQUAL "even")
      target_link_libraries(${target} PRIVATE ${ATB_BLAS})
    endif()
    if(kind STREQUAL "even" AND ATB_CRYPTO)
      target_link_libraries(${target} PRIVATE ${ATB_CRYPTO})
    endif()
    target_link_libraries(${target} PRIVATE Threads::Threads)
    add_dependencies(atblocks ${target})
  endforeach()
endforeach()
message(STATUS "atblocks even kernel cache key ${ATB_EVEN_DIGEST}")
