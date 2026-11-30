// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Residue data of the repository (see residue_data.h).
#include "atblocks/residue_data.h"
#include "core/modular.h"
#include <zlib.h>

namespace atblocks {
namespace {
void require(bool ok, const std::string &what) {
    if (!ok)
        throw std::runtime_error("atblocks residues: " + what);
}
std::string traceFile(const std::string &dir, int n) {
    return dir + "/traces/n" + std::to_string(n) + ".tsv.gz";
}
std::vector<std::string> split(const std::string &s, char c) {
    std::vector<std::string> out;
    size_t start = 0;
    for (size_t i = 0; i <= s.size(); i++)
        if (i == s.size() || s[i] == c) {
            out.push_back(s.substr(start, i - start));
            start = i + 1;
        }
    return out;
}
uint64_t number(const std::string &s) {
    require(!s.empty() && s.find_first_not_of("0123456789") == std::string::npos, "not a number: " + s);
    return std::stoull(s);
}
Part parsePartition(const std::string &s) {
    require(s.size() >= 2 && s.front() == '(' && s.back() == ')', "not a partition: " + s);
    Part nu;
    std::string inner = s.substr(1, s.size() - 2);
    if (!inner.empty())
        for (auto &x : split(inner, ','))
            nu.push_back((int)number(x));
    for (size_t i = 0; i < nu.size(); i++)
        require(nu[i] > 0 && (i == 0 || nu[i] <= nu[i - 1]), "not a partition: " + s);
    require(partitionText(nu) == s, "partition not in normal form: " + s);
    return nu;
}
}  // namespace

Kernel kernelOfOrder(int n) {
    return n <= 14 ? Kernel::Reference : n % 2 ? Kernel::Odd : Kernel::Even;
}

Catalogue planCatalogue(int n) {
    if (n < 3 || n > 16)
        throw std::runtime_error("atblocks: supported orders 3..16");
    if (kernelOfOrder(n) == Kernel::Reference)
        return referenceCatalogue(makeWholePlan(n, false));
    TowerPlan t = fullTower(n);
    if (n % 2 == 0)
        t = restrictedPlan(t);
    Catalogue c;
    for (auto &e : t.end) {
        require(e.weight == endWeightHookContent(e.nu, n - 1), "planner weight differs from the hook-content formula");
        const BasisNode &left = t.nodes[(size_t)e.left];
        require(c.emplace(e.nu, CatalogueEntry{e.weight, left.q, left.ambient}).second, "duplicate partition");
    }
    return c;
}

std::vector<std::pair<uint64_t, uint64_t>> readAtResidues(const std::string &dir, int n) {
    Json x = readJson(dir + "/at-residues.json");
    const Json *rows = x.find(std::to_string(n));
    require(rows != nullptr, "at-residues.json has no order " + std::to_string(n));
    std::vector<std::pair<uint64_t, uint64_t>> out;
    for (size_t i = 0; i < rows->size(); i++) {
        const Json &r = rows->at(i);
        require(r.size() == 2, "at-residues.json: entries are [p, residue]");
        uint64_t p = (uint64_t)r.intAt(0), a = (uint64_t)r.intAt(1);
        require(isPrime(p) && a < p, "at-residues.json: invalid field " + std::to_string(p));
        out.push_back({p, a});
    }
    return out;
}

TraceFields readTraceResidues(const std::string &dir, int n) {
    std::vector<std::string> lines = split(readFileText(traceFile(dir, n)), '\n');
    while (!lines.empty() && lines.back().empty())
        lines.pop_back();
    require(!lines.empty(), "empty trace file of order " + std::to_string(n));
    std::vector<std::string> head = split(lines[0], '\t');
    require(head.size() >= 2 && head[0] == "nu", "trace file header");
    TraceFields fields;
    for (size_t k = 1; k < head.size(); k++) {
        uint64_t p = number(head[k]);
        require(isPrime(p), "trace file: " + head[k] + " is not prime");
        fields.push_back({p, {}});
    }
    for (size_t i = 1; i < lines.size(); i++) {
        std::vector<std::string> cells = split(lines[i], '\t');
        require(cells.size() == head.size(), "trace file: line " + std::to_string(i + 1) + " has the wrong length");
        Part nu = parsePartition(cells[0]);
        for (size_t k = 1; k < cells.size(); k++) {
            uint64_t t = number(cells[k]);
            require(t < fields[k - 1].first, "trace file: noncanonical residue in line " + std::to_string(i + 1));
            require(fields[k - 1].second.emplace(nu, t).second, "trace file: duplicate partition " + cells[0]);
        }
    }
    return fields;
}

void writeTraceResidues(const std::string &dir, int n, const TraceFields &fields) {
    require(!fields.empty(), "no fields to write");
    std::string text = "nu";
    for (auto &f : fields)
        text += "\t" + std::to_string(f.first);
    text += "\n";
    for (auto &kv : fields[0].second) {
        text += partitionText(kv.first);
        for (auto &f : fields) {
            auto it = f.second.find(kv.first);
            require(it != f.second.end() && f.second.size() == fields[0].second.size(),
                    "the fields have different partitions");
            text += "\t" + std::to_string(it->second);
        }
        text += "\n";
    }
    std::string path = traceFile(dir, n);
    gzFile g = gzopen(path.c_str(), "wb9");
    require(g != nullptr, "cannot write " + path);
    require(gzwrite(g, text.data(), (unsigned)text.size()) == (int)text.size(), "cannot write " + path);
    require(gzclose(g) == Z_OK, "cannot write " + path);
}

VerifyOrder verifyResidues(const std::string &dir, int n) {
    double t0 = nowSeconds();
    VerifyOrder V;
    V.n = n;
    Kernel kind = kernelOfOrder(n);
    Catalogue cat = planCatalogue(n);
    V.types = cat.size();
    V.checks.push_back(std::to_string(cat.size()) + " partitions with weights from the planner (" + kernelName(kind) +
                       " kernel), weights equal to the hook-content formula");
    auto at = readAtResidues(dir, n);
    TraceFields fields = readTraceResidues(dir, n);
    require(fields.size() == at.size(), "trace file and at-residues.json differ in the number of fields");
    for (size_t i = 0; i < fields.size(); i++) {
        const uint64_t p = fields[i].first;
        const auto &traces = fields[i].second;
        require(p == at[i].first, "trace file and at-residues.json differ in the primes");
        require(traces.size() == cat.size(), "field " + std::to_string(p) + ": missing or extra partitions");
        for (auto &kv : cat)
            require(traces.count(kv.first) == 1, "field " + std::to_string(p) + ": missing " + partitionText(kv.first));
        if (n % 2 == 0)
            for (auto &kv : traces) {
                auto it = traces.find(partner(kv.first, n));
                require(it != traces.end() && it->second == kv.second,
                        "field " + std::to_string(p) + ": complementary traces differ at " + partitionText(kv.first));
            }
        auto nd = normalized(traces, n, cat, kind);
        mpz_class P = mpz_class(std::to_string(p));
        require(modNonneg(nd.first * invMod(nd.second, P), P) == mpz_class(std::to_string(at[i].second)),
                "field " + std::to_string(p) + ": normalised weighted sum differs from at-residues.json");
    }
    V.checks.push_back("every field: all partitions of the plan, canonical residues, " +
                       std::string(n % 2 == 0 ? "complementary partitions with equal traces, " : "") +
                       "normalised weighted sum equal to its residue in at-residues.json");
    V.residues = at;
    Reconstruction R = reconstruct(n, at);
    for (auto &c : R.checks)
        V.checks.push_back(c);
    V.at = R.at;
    V.fields = at.size();
    V.seconds = nowSeconds() - t0;
    return V;
}
}  // namespace atblocks
