// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Small inverse diagonal blocks of the end LDL factor, reused across all
// trailing solves and both symmetric forms. No inverse of the whole matrix.
static int close_inverse_mode = 2;
static bool close_inverse_verify = false;
static std::atomic<W> close_inverse_jobs{0}, close_inverse_entries{0}, close_inverse_capacity{0},
    close_inverse_released{0}, close_inverse_peak{0};
static std::atomic<W> close_inverse_blocks{0}, close_inverse_checks{0}, close_inverse_left_calls{0},
    close_inverse_right_calls{0}, close_inverse_diagonal_calls{0}, close_inverse_terms{0};
static void close_inverse_config() {
    if (const char *p = std::getenv("AT_JACKSON_CLOSE_INVERSES")) {
        std::string s = p;
        if (s != "0" && s != "1" && s != "2")
            throw std::runtime_error("closing inverse mode");
        close_inverse_mode = std::stoi(s);
    }
    if (const char *p = std::getenv("AT_JACKSON_VERIFY_CLOSE_INVERSES")) {
        std::string s = p;
        if (s != "0" && s != "1")
            throw std::runtime_error("closing inverse verification");
        close_inverse_verify = s == "1";
    }
    if (close_inverse_verify && !close_inverse_mode)
        throw std::runtime_error("closing inverse verification requires cache");
}
struct CloseInverses {
    int panel;
    std::vector<Matrix> blocks;
    W bytes = 0;
    CloseInverses(const Matrix &L, int p) : panel(p) {
        for (int start = 0; start < L.r; start += panel) {
            check();
            int b = std::min(panel, L.r - start);
            Matrix inverse = eye(b);
            for (int i = 0; i < b; i++)
                for (int j = 0; j < i; j++) {
                    U sum = 0;
                    for (int k = j; k < i; k++)
                        sum = plus(sum, mul(L.v[W(start + i) * L.c + start + k], inverse.v[W(k) * b + j]));
                    inverse.v[W(i) * b + j] = minus(0, sum);
                }
            if (close_inverse_verify) {
                Matrix original(b, b);
                for (int i = 0; i < b; i++)
                    std::copy_n(L.v.begin() + W(start + i) * L.c + start, b, original.v.begin() + W(i) * b);
                if (multiply(original, inverse).v != eye(b).v)
                    throw std::runtime_error("closing inverse block product");
                close_inverse_checks++;
            }
            bytes += sizeof(U) * inverse.v.capacity();
            close_inverse_entries += inverse.v.size();
            close_inverse_blocks++;
            blocks.push_back(std::move(inverse));
        }
        close_inverse_jobs++;
        close_inverse_capacity += bytes;
        symupdate_peak(close_inverse_peak, bytes);
    }
    CloseInverses(const CloseInverses &) = delete;
    ~CloseInverses() { close_inverse_released += bytes; }
    const Matrix &at(int start) const {
        if (start < 0 || start % panel || size_t(start / panel) >= blocks.size())
            throw std::runtime_error("closing inverse offset");
        return blocks[start / panel];
    }
};
static Matrix cached_congruence_diagonal(const Matrix &L, int start, Matrix H, const CloseInverses &cache) {
    if (close_inverse_mode < 2)
        return congruence_diagonal(L, start, std::move(H));
    const auto &inverse = cache.at(start);
    int b = H.r;
    for (int i = 0; i < b; i++)
        for (int j = 0; j < i; j++)
            H.v[W(j) * b + i] = H.v[W(i) * b + j];
    auto result = multiply(multiply(inverse, H), transpose(inverse));
    close_inverse_diagonal_calls++;
    close_inverse_terms += 2 * W(b) * b * b;
    congruence_dense_terms += 2 * W(b) * b * b;
    return result;
}
static void cached_congruence_left_solve(const Matrix &L, int offset, Matrix &B, int panel,
                                         const CloseInverses &cache) {
    int n = B.r, m = B.c;
    W updates = 0, old_updates = 0, products = 0, max_rows = 0, scratch = 0;
    for (int start = 0; start < n; start += panel) {
        check();
        int end = std::min(n, start + panel), b = end - start;
        const auto &inverse = cache.at(offset + start);
        if (inverse.r != b)
            throw std::runtime_error("closing inverse left shape");
        auto solved = dense(inverse.v.data(), B.v.data() + W(start) * m, b, m, b);
        std::copy(solved.begin(), solved.end(), B.v.begin() + W(start) * m);
        close_inverse_left_calls++;
        close_inverse_terms += W(b) * b * m;
        congruence_dense_terms += W(b) * b * m;
        int step = wide_close_enabled ? std::max(1, n) : 128;
        for (int row = end; row < n; row += step) {
            int h = std::min(step, n - row);
            Matrix A(h, b);
            for (int i = 0; i < h; i++)
                std::copy_n(L.v.begin() + W(offset + row + i) * L.c + offset + start, b,
                            A.v.begin() + W(i) * b);
            auto update = dense(A.v.data(), B.v.data() + W(start) * m, h, m, b);
            congruence_dense_terms += W(h) * m * b;
            updates++;
            old_updates += (h + 127) / 128;
            products += W(h) * m * b;
            max_rows = std::max<W>(max_rows, h);
            scratch = std::max<W>(scratch, 12 * W(h) * b + 8 * W(b) * m + 12 * W(h) * m);
            for (W i = 0; i < update.size(); i++)
                B.v[W(row) * m + i] = minus(B.v[W(row) * m + i], update[i]);
        }
    }
    wide_close_solves++;
    wide_close_updates += updates;
    wide_close_old_updates += old_updates;
    wide_close_terms += products;
    wide_close_peak(wide_close_max_rows, max_rows);
    wide_close_peak(wide_close_scratch_peak, scratch);
}
static void close_inverse_output(std::ostream &out) {
    out << ",\"close_inverse_mode\":" << close_inverse_mode
        << ",\"close_inverse_verify\":" << (close_inverse_verify ? "true" : "false")
        << ",\"close_inverse_jobs\":" << close_inverse_jobs
        << ",\"close_inverse_entries\":" << close_inverse_entries
        << ",\"close_inverse_capacity\":" << close_inverse_capacity
        << ",\"close_inverse_released\":" << close_inverse_released
        << ",\"close_inverse_peak\":" << close_inverse_peak
        << ",\"close_inverse_blocks\":" << close_inverse_blocks
        << ",\"close_inverse_checks\":" << close_inverse_checks
        << ",\"close_inverse_left_calls\":" << close_inverse_left_calls
        << ",\"close_inverse_right_calls\":" << close_inverse_right_calls
        << ",\"close_inverse_diagonal_calls\":" << close_inverse_diagonal_calls
        << ",\"close_inverse_terms\":" << close_inverse_terms;
}
