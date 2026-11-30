// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
#pragma once
// Minimal JSON reader (also gzip files, through zlib), used for the atblocks kernel outputs, plans and
// archived modules and for imported trace tables. Integers are kept exactly: small ones as int64, larger ones
// as decimal text (mpz on request). Arrays whose elements are all small integers are stored compactly in
// `ints` (the archived AT(16) modules hold millions of pivot indices). Duplicate keys are an error.
#include "core/common.h"

struct Json {
    enum Type { Null, Bool, Int, BigInt, Real, String, Array, IntArray, Object } type = Null;
    int64_t i = 0;  // Int, Bool
    double r = 0;   // Real
    std::string s;  // String, BigInt (decimal text), Real (text)
    std::vector<Json> arr;
    std::vector<int64_t> ints;
    std::vector<std::pair<std::string, Json>> obj;  // in file order

    bool has(const std::string &key) const;
    const Json &operator[](const std::string &key) const;  // throws if missing
    const Json *find(const std::string &key) const;
    int64_t integer() const;   // Int only
    mpz_class bigint() const;  // Int or BigInt
    const std::string &str() const;
    size_t size() const;  // Array or IntArray
    int64_t intAt(size_t k) const;
    const Json &at(size_t k) const;  // Array only
    bool isNull() const { return type == Null; }

    // building values (receipts and records of the atblocks runs)
    static Json number(int64_t v);
    static Json number(const mpz_class &v);
    static Json real(double v);
    static Json text(const std::string &v);
    static Json boolean(bool v);
    static Json object();
    static Json array();
    static Json integers(const std::vector<int64_t> &v);
    Json &set(const std::string &key, Json v);  // Object: replaces an existing key, else appends
    Json &push(Json v);                         // Array
    bool operator==(const Json &o) const;       // structural; object keys compared as sets
    bool operator!=(const Json &o) const { return !(*this == o); }
};

Json parseJson(const std::string &text);
// JSON text; sortKeys: object keys in byte order (canonical form for hashes), indent < 0: one line
std::string jsonText(const Json &v, bool sortKeys = false, int indent = -1);
// writes PATH.tmp and renames it to PATH (no half-written records after an interruption)
void saveJson(const std::string &path, const Json &v);
// the bytes of a file, transparently decompressing .gz
std::string readFileText(const std::string &path);
Json readJson(const std::string &path);
