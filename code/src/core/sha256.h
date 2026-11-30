// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// SHA-256 (FIPS 180-4), hex digests; used for the manifest and module checksums of the atblocks archive.
#include "core/common.h"

std::string sha256Hex(const std::string &bytes);
std::string sha256File(const std::string &path);  // of the raw file bytes (not decompressed)

// incremental SHA-256 over several buffers (e.g. the sections of a binary file), same digest as sha256Hex of
// the concatenation
class Sha256Stream {
  public:
    Sha256Stream();
    ~Sha256Stream();
    void update(const void *data, size_t len);
    std::string hex();  // finishes the digest; call once

  private:
    struct State;
    std::unique_ptr<State> s_;
};
