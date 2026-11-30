// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// The scheduler keeps the original packed-array reserve R0. A closing job
// gets gross_workspace-3*q^2: before retirement its unpacked arrays fit in
// that amount; afterwards its own released packed inputs cover the credit.
static bool consume_end_enabled = true;
static std::atomic<W> consume_end_calls{0}, consume_end_released{0}, consume_end_credit{0},
    consume_end_unpack_peak{0};
static W consume_end_remaining = 0;
static void consume_end_config() {
    if (const char *s = std::getenv("AT_JACKSON_CONSUME_END")) {
        std::string v = s;
        if (v != "0" && v != "1")
            throw std::runtime_error("consume end flag");
        consume_end_enabled = v == "1";
    }
}
static PrincipalSelection consume_end_unpack(GlobalPick &source, GlobalSide &left, GlobalSide &right,
                                             Matrix &K, Matrix &J, W work) {
    const W q = source.meta.selected.size();
    W before = source.bytes() + 2 * (left.form.capacity() + right.form.capacity());
    if (!q || left.q != int(q) || right.q != int(q) || before != 3 * q * q + 9 * q)
        throw std::runtime_error("consume packed shape or capacity");
    K = left.unpack();
    J = right.unpack();
    auto p = source.unpack();
    if (K.v.capacity() != q * q || J.v.capacity() != q * q || p.triangle.v.capacity() != q * q ||
        p.gram.v.capacity() || p.selected.capacity() != q || p.diagonal.capacity() != q ||
        p.inverse.capacity() != q)
        throw std::runtime_error("consume unpacked capacity");
    W unpacked = 4 * (K.v.capacity() + J.v.capacity() + p.triangle.v.capacity() + p.selected.capacity() +
                      p.diagonal.capacity() + p.inverse.capacity());
    if (unpacked != 12 * q * q + 12 * q || unpacked > work)
        throw std::runtime_error("consume transition workspace");
    W peak = consume_end_unpack_peak.load();
    while (peak < unpacked && !consume_end_unpack_peak.compare_exchange_weak(peak, unpacked)) {
    }
    std::vector<uint16_t>().swap(left.form);
    std::vector<uint16_t>().swap(right.form);
    std::vector<uint16_t>().swap(source.lower);
    std::vector<uint16_t>().swap(source.di);
    std::vector<int>().swap(source.meta.selected);
    if (source.bytes() || left.form.capacity() || right.form.capacity() || source.meta.gram.v.capacity() ||
        source.meta.triangle.v.capacity() || source.meta.diagonal.capacity() ||
        source.meta.inverse.capacity())
        throw std::runtime_error("consume end retirement");
    consume_end_calls++;
    consume_end_released += before;
    consume_end_credit += 3 * q * q;
    return p;
}
static void consume_end_output(std::ostream &out) {
    out << ",\"consume_end_enabled\":" << (consume_end_enabled && global_enabled ? "true" : "false")
        << ",\"consume_end_calls\":" << consume_end_calls
        << ",\"consume_end_released_bytes\":" << consume_end_released
        << ",\"consume_end_credit_bytes\":" << consume_end_credit
        << ",\"consume_end_unpack_peak\":" << consume_end_unpack_peak
        << ",\"consume_end_remaining_bytes\":" << consume_end_remaining;
}
