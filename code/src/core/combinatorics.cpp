// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Shared combinatorics: partitions, factorials, hook length dimensions, and the wall clock.
#include "core/combinatorics.h"

mpz_class fact(int x) {
    mpz_class r;
    mpz_fac_ui(r.get_mpz_t(), x);
    return r;
}

static void partitionsRec(int rest, int mx, int maxParts, int minPart, Partition &cur,
                          std::vector<Partition> &out) {
    if (rest == 0) {
        out.push_back(cur);
        return;
    }
    if (maxParts >= 0 && (int)cur.size() == maxParts)
        return;
    for (int x = std::min(rest, mx); x >= minPart; x--) {
        cur.push_back(x);
        partitionsRec(rest - x, x, maxParts, minPart, cur, out);
        cur.pop_back();
    }
}

std::vector<Partition> partitions(int m, int maxPart, int maxParts, int minPart) {
    std::vector<Partition> out;
    Partition cur;
    partitionsRec(m, maxPart, maxParts, std::max(minPart, 1), cur, out);
    return out;
}

int partitionSize(const Partition &lam) {
    int s = 0;
    for (int x : lam)
        s += x;
    return s;
}

Partition conjugate(const Partition &lam) {
    Partition c(lam.empty() ? 0 : lam[0], 0);
    for (int x : lam)
        for (int j = 0; j < x; j++)
            c[j]++;
    return c;
}

std::string partitionText(const Partition &lam) {
    std::string s = "(";
    for (size_t i = 0; i < lam.size(); i++)
        s += (i ? "," : "") + std::to_string(lam[i]);
    return s + ")";
}

mpz_class hookDim(const Partition &lam) {
    mpz_class h = 1;
    for (size_t i = 0; i < lam.size(); i++)
        for (int j = 0; j < lam[i]; j++) {
            int leg = 0;
            for (size_t i2 = i + 1; i2 < lam.size(); i2++)
                if (lam[i2] > j)
                    leg++;
            h *= (lam[i] - j - 1) + leg + 1;
        }
    return fact(partitionSize(lam)) / h;
}

mpz_class centralizer(const Partition &theta) {
    std::map<int, int> mult;
    for (int k : theta)
        mult[k]++;
    mpz_class z = 1;
    for (auto &km : mult) {
        z *= fact(km.second);
        for (int i = 0; i < km.second; i++)
            z *= km.first;
    }
    return z;
}

mpz_class glDimension(const Partition &lam, int d) {
    if ((int)lam.size() > d)
        throw std::runtime_error("glDimension: partition longer than d");
    std::vector<int> p(lam);
    p.resize(d, 0);
    mpz_class num = 1, den = 1;
    for (int i = 0; i < d; i++)
        for (int j = i + 1; j < d; j++) {
            num *= p[i] - p[j] + j - i;
            den *= j - i;
        }
    if (num % den != 0)
        throw std::runtime_error("glDimension: nonintegral Weyl dimension");
    return num / den;
}

mpz_class glDimensionHookContent(const Partition &lam, int d) {
    mpq_class w = 1;
    for (size_t i = 0; i < lam.size(); i++)
        for (int j = 0; j < lam[i]; j++) {
            int hook = lam[i] - j;
            for (size_t k = i + 1; k < lam.size(); k++)
                hook += lam[k] > j;
            w *= mpq_class(d + j - (int)i, hook);
        }
    w.canonicalize();
    if (w.get_den() != 1)
        throw std::runtime_error("glDimensionHookContent: nonintegral value");
    return w.get_num();
}

Partition boxComplement(const Partition &nu, int d, int m) {
    Partition out;
    for (int i = d - 1; i >= 0; i--) {
        int x = m - (i < (int)nu.size() ? nu[i] : 0);
        if (x)
            out.push_back(x);
    }
    return out;
}

double nowSeconds() {
    return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
