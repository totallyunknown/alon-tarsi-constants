// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// The selected LDL prefix never changes. Cache inverses only after a whole
// diagonal block has become final, and reuse them for later candidate panels.
// A partial last block keeps the original scalar elimination. No new pivots.
static int select_inverse_block = []() {
    int b = 128;
    if (const char *s = std::getenv("AT_JACKSON_SELECT_INVERSE_BLOCK"))
        b = std::stoi(s);
    if (b < 32 || b > 256 || b % 32)
        throw std::runtime_error("selection inverse block size");
    return b;
}();
static bool select_inverse_verify = std::getenv("AT_JACKSON_SELECT_INVERSE_VERIFY") &&
                                    std::string(std::getenv("AT_JACKSON_SELECT_INVERSE_VERIFY")) == "1";
static std::atomic<W> select_inverse_blocks{0}, select_inverse_entries{0}, select_inverse_checks{0};
static std::atomic<W> select_inverse_solves{0}, select_inverse_updates{0}, select_inverse_terms{0};
static std::atomic<W> select_inverse_selector_checks{0}, select_inverse_checked_entries{0};
static W select_inverse_extra(W q) {
    W b = select_inverse_block;
    return 16 * q * b + 20 * b * b;
}
struct SelectInverseCache {
    std::vector<Matrix> blocks;
    void solve(const Matrix &L, int prefix, Matrix &C) {
        const int b = select_inverse_block, m = C.c;
        if (C.r != prefix || prefix > L.r)
            throw std::runtime_error("selection inverse shape");
        while (int(blocks.size()) < prefix / b) {
            int offset = int(blocks.size()) * b;
            Matrix inverse(b, b);
            for (int i = 0; i < b; i++) {
                if (L.v[W(offset + i) * L.c + offset + i] != 1)
                    throw std::runtime_error("selection inverse unit diagonal");
                inverse.v[W(i) * b + i] = 1;
                for (int k = 0; k < i; k++) {
                    U f = L.v[W(offset + i) * L.c + offset + k];
                    if (f)
                        for (int j = 0; j <= k; j++)
                            inverse.v[W(i) * b + j] =
                                minus(inverse.v[W(i) * b + j], mul(f, inverse.v[W(k) * b + j]));
                }
            }
            if (select_inverse_verify) {
                Matrix original(b, b);
                for (int i = 0; i < b; i++)
                    std::copy_n(L.v.begin() + W(offset + i) * L.c + offset, b, original.v.begin() + W(i) * b);
                auto product = dense(original.v.data(), inverse.v.data(), b, b, b);
                for (int i = 0; i < b; i++)
                    for (int j = 0; j < b; j++)
                        if (product[W(i) * b + j] != U(i == j))
                            throw std::runtime_error("selection inverse product");
                select_inverse_checks++;
            }
            select_inverse_blocks++;
            select_inverse_entries += inverse.v.size();
            blocks.push_back(std::move(inverse));
        }
        for (int start = 0; start < prefix;) {
            check();
            int width;
            if (start + b <= prefix) {
                width = b;
                const auto &inverse = blocks.at(start / b);
                auto solved = dense(inverse.v.data(), C.v.data() + W(start) * m, b, m, b);
                std::copy(solved.begin(), solved.end(), C.v.begin() + W(start) * m);
                select_inverse_solves++;
                select_inverse_terms += W(b) * b * m;
            } else {
                width = std::min(32, prefix - start);
                for (int i = start; i < start + width; i++)
                    for (int k = start; k < i; k++) {
                        U f = L.v[W(i) * L.c + k];
                        if (f)
                            for (int j = 0; j < m; j++)
                                C.v[W(i) * m + j] = minus(C.v[W(i) * m + j], mul(f, C.v[W(k) * m + j]));
                    }
            }
            int end = start + width;
            if (end < prefix) {
                int h = prefix - end;
                Matrix A(h, width);
                for (int i = 0; i < h; i++)
                    std::copy_n(L.v.begin() + W(end + i) * L.c + start, width, A.v.begin() + W(i) * width);
                auto update = dense(A.v.data(), C.v.data() + W(start) * m, h, m, width);
                for (W i = 0; i < update.size(); i++)
                    C.v[W(end) * m + i] = minus(C.v[W(end) * m + i], update[i]);
                select_inverse_updates++;
                select_inverse_terms += W(h) * m * width;
            }
            start = end;
        }
    }
};
static void select_inverse_output(std::ostream &out) {
    out << ",\"select_inverse_block\":" << select_inverse_block
        << ",\"select_inverse_blocks\":" << select_inverse_blocks
        << ",\"select_inverse_entries\":" << select_inverse_entries
        << ",\"select_inverse_checks\":" << select_inverse_checks
        << ",\"select_inverse_solves\":" << select_inverse_solves
        << ",\"select_inverse_updates\":" << select_inverse_updates
        << ",\"select_inverse_terms\":" << select_inverse_terms
        << ",\"select_inverse_selector_checks\":" << select_inverse_selector_checks
        << ",\"select_inverse_checked_entries\":" << select_inverse_checked_entries;
}
