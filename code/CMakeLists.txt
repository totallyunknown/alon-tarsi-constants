# Copyright (c) 2026 Nils Juenemann
# SPDX-License-Identifier: CC-BY-4.0
cmake_minimum_required(VERSION 3.20)
project(atblocks CXX)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
if(NOT CMAKE_BUILD_TYPE)
  set(CMAKE_BUILD_TYPE Release)
endif()
set(CMAKE_CXX_FLAGS_RELEASE "-O3")
# never -ffast-math: the kernels rely on exact binary64 products (src/atblocks/exactness.h)

find_package(Threads REQUIRED)
find_package(ZLIB REQUIRED)
find_path(GMP_INCLUDE_DIR gmpxx.h HINTS /opt/homebrew/include /usr/local/include)
find_library(GMP_LIB gmp HINTS /opt/homebrew/lib /usr/local/lib)
find_library(GMPXX_LIB gmpxx HINTS /opt/homebrew/lib /usr/local/lib)
if(NOT GMP_INCLUDE_DIR OR NOT GMP_LIB OR NOT GMPXX_LIB)
  message(FATAL_ERROR "GMP with C++ bindings (gmpxx) not found")
endif()

# driver: planner, kernel processes, field normalisation, CRT, archive verification
file(GLOB_RECURSE ATB_SOURCES CONFIGURE_DEPENDS ${CMAKE_SOURCE_DIR}/src/*.cpp)
list(FILTER ATB_SOURCES EXCLUDE REGEX ".*/atblocks/kernels/.*")
list(FILTER ATB_SOURCES EXCLUDE REGEX ".*/src/main\\.cpp$")
add_library(atbcore STATIC ${ATB_SOURCES})
target_include_directories(atbcore PUBLIC ${CMAKE_SOURCE_DIR}/src ${GMP_INCLUDE_DIR})
target_link_libraries(atbcore PUBLIC ${GMPXX_LIB} ${GMP_LIB} Threads::Threads ZLIB::ZLIB)
# the driver starts the native kernels, which are built next to it
target_compile_definitions(atbcore PRIVATE ATBLOCKS_KERNEL_DIR="${CMAKE_BINARY_DIR}")

add_executable(atblocks ${CMAKE_SOURCE_DIR}/src/main.cpp)
target_link_libraries(atblocks PRIVATE atbcore)

# the native kernels (reference, odd, even), each with and without BLAS
include(cmake/atblocks_kernels.cmake)
