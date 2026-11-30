// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Canonical input coordinates remain unchanged. Only stored local factors
// and their consumers use this compact column address space.
static bool compact_ready = false;
static std::map<int, std::vector<int>> compact_columns, compact_positions;
static W compact_pick_bytes = 0, compact_column_bytes = 0;
static int compact_token(int row, int original) {
    return original < 0 ? row : -1 - original;
}
static void compact_remap(SelectedLocation &loc) {
    if (!compact_ready)
        return;
    const auto &positions = compact_positions.at(compact_token(loc.rid, loc.original));
    for (auto &x : loc.selected) {
        if (x.second < 0 || size_t(x.second) >= positions.size() || positions[x.second] < 0)
            throw std::runtime_error("unprepared compact column");
        x.second = positions[x.second];
    }
    // An original consecutive run stays consecutive after an order-preserving
    // subset compaction. Keeping its boundary is valid (possibly nonmaximal).
    for (auto run : loc.runs)
        for (int j = 1; j < run.count; j++)
            if (loc.selected[run.start + j].second != loc.selected[run.start + j - 1].second + 1)
                throw std::runtime_error("compact consecutive run");
}
static int compact_width(int token) {
    return compact_columns.at(token).size();
}
