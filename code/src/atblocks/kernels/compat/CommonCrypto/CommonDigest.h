// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Linux compatibility for the unchanged frozen cache/spool SHA-256 calls.
#include <openssl/sha.h>
using CC_LONG = unsigned int;
using CC_SHA256_CTX = SHA256_CTX;
#define CC_SHA256_DIGEST_LENGTH SHA256_DIGEST_LENGTH
#define CC_SHA256_Init SHA256_Init
#define CC_SHA256_Update SHA256_Update
#define CC_SHA256_Final SHA256_Final
