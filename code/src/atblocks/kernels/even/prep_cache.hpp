// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Same-field local operators and basis-free target forms. Keys follow the
// semantic dependency DAG bound to actual canonical bases, never local IDs.
struct PCBody {
    std::vector<int> indices;
    std::vector<Matrix> matrices;
    std::vector<U> diagonal;
};
struct PCObject {
    int kind, id;
    std::vector<int> targets;
};  // 1 row, 2 whole, 3 composed, 4 basis-free target
static int pc_mode = 0;
static bool pc_cache_composed = false, pc_cut_requested = true, pc_cut_active = false;
static std::vector<BCDigest> pc_row_keys, pc_whole_keys, pc_compose_keys;
static std::vector<uint8_t> pc_row_key_state, pc_whole_key_state, pc_compose_key_state;
static std::vector<uint8_t> pc_row_required, pc_whole_required;
static W pc_cut_rows = 0, pc_cut_wholes = 0, pc_key_count = 0;
static double pc_key_seconds = 0;
static std::vector<BCDigest> pc_row_fp, pc_whole_fp, pc_compose_fp;
static std::vector<uint8_t> pc_row_ready, pc_whole_ready, pc_compose_ready;
static std::atomic<W> pc_hits[5]{}, pc_misses[5]{}, pc_writes[5]{}, pc_values[5]{}, pc_compared[5]{},
    pc_read_ns[5]{}, pc_write_ns[5]{};
static std::atomic<W> pc_uncached[5]{};
static void pc_config() {
    if (const char *s = std::getenv("AT_PREP_CACHE_MODE"))
        pc_mode = std::stoi(s);
    if (!pc_mode)
        return;
    if (pc_mode < 1 || pc_mode > 3 || !bc_mode || (pc_mode == 1 && bc_mode != 1))
        throw std::runtime_error("preparation cache configuration");
    if (const char *s = std::getenv("AT_PREP_CACHE_COMPOSE")) {
        std::string v = s;
        if (v != "0" && v != "1")
            throw std::runtime_error("preparation cache composed policy");
        pc_cache_composed = v == "1";
    }
    if (const char *s = std::getenv("AT_PREP_CACHE_CUT")) {
        std::string v = s;
        if (v != "0" && v != "1")
            throw std::runtime_error("preparation cache cut policy");
        pc_cut_requested = v == "1";
    }
    pc_row_keys.resize(rows.size());
    pc_row_key_state.assign(rows.size(), 0);
    pc_row_required.assign(rows.size(), 0);
    pc_whole_keys.resize(whole_jobs.size());
    pc_whole_key_state.assign(whole_jobs.size(), 0);
    pc_whole_required.assign(whole_jobs.size(), 0);
    pc_compose_keys.resize(compose_jobs.size());
    pc_compose_key_state.assign(compose_jobs.size(), 0);
    pc_row_fp.resize(rows.size());
    pc_row_ready.assign(rows.size(), 0);
    pc_whole_fp.resize(whole_jobs.size());
    pc_whole_ready.assign(whole_jobs.size(), 0);
    pc_compose_fp.resize(compose_jobs.size());
    pc_compose_ready.assign(compose_jobs.size(), 0);
}
static std::vector<int> pc_targets(int rid) {
    auto ts = rows[rid].targets;
    std::sort(ts.begin(), ts.end(), [](int a, int b) {
        return std::tie(nodes[a].nu, nodes[a].content) < std::tie(nodes[b].nu, nodes[b].content);
    });
    return ts;
}
static void pc_hash_fp(BCHash &h, const std::vector<BCDigest> &fp, const std::vector<uint8_t> &ready, int i) {
    if (!ready.at(i))
        throw std::runtime_error("preparation cache dependency absent");
    h.bytes(fp.at(i).data(), 32);
}
static void pc_hash_basis(BCHash &h, int i) {
    pc_hash_fp(h, bc_fingerprints, bc_ready, i);
}
static PCObject pc_row_object(int id) {
    return PCObject{1, id, pc_targets(id)};
}
static PCObject pc_whole_object(int id) {
    return PCObject{target_minor_active.at(whole_jobs[id].node) ? 4 : 2, id, {}};
}
static BCDigest pc_key(const PCObject &);
static void pc_hash_key(BCHash &h, const PCObject &o) {
    auto k = pc_key(o);
    h.bytes(k.data(), 32);
}
static BCDigest pc_uncached_key(const PCObject &o) {
    BCHash h;
    std::string binding = AT_BASIS_CACHE_BUILD;
    h.bytes(binding.data(), binding.size());
    h.word(2);
    h.word(P);
    h.word(o.kind);
    h.word(new_gate_mode);
    h.word(local_pivot_mode);
    h.word(local_group_mode);
    h.word(local_mix_mode);
    h.word(input_minor_enabled);
    h.word(pivot_whole);
    h.word(principal_panel_size);
    h.word(factor_panel_size);
    if (o.kind == 1) {
        const auto &r = rows[o.id];
        const auto &s = nodes[r.source];
        pc_hash_basis(h, r.source);
        h.word(r.mask);
        h.word(o.targets.size());
        for (int t : o.targets)
            pc_hash_basis(h, t);
        for (int c : s.child_ids) {
            auto it = row_ids.find({c, r.mask & ((1 << (s.d - 1)) - 1)});
            h.word(it != row_ids.end());
            if (it != row_ids.end())
                pc_hash_key(h, pc_row_object(it->second));
        }
    } else if (o.kind == 2 || o.kind == 4) {
        const auto &w = whole_jobs[o.id];
        const auto &z = nodes[w.node];
        h.word(w.hole);
        if (o.kind == 4) {
            auto k = bc_key(w.node);
            h.bytes(k.data(), 32);
        } else
            pc_hash_basis(h, w.node);
        for (int c : z.child_ids) {
            int rid = row_ids.at({c, (1 << (z.d - 1)) - 1});
            pc_hash_key(h, pc_row_object(rid));
            auto ts = pc_targets(rid);
            h.word(ts.size());
            for (int t : ts)
                pc_hash_key(h, PCObject{3, compose_ids.at({rid, t, w.hole}), {}});
        }
    } else if (o.kind == 3) {
        const auto &c = compose_jobs[o.id];
        h.word(c.hole);
        pc_hash_key(h, pc_row_object(c.row));
        pc_hash_key(h, pc_whole_object(whole_ids.at({c.target, c.hole})));
        pc_hash_basis(h, c.target);
    } else
        throw std::runtime_error("preparation cache object kind");
    return h.finish();
}
// Computed serially before any row/whole workers. A key is a recipe, not a
// claim about the payload; the latter is checked on every load. Recipes use
// actual canonical basis fingerprints, fixed source/options, and recursively
// the recipes of all operator dependencies. Recursion strictly decreases
// depth, except composed -> row/whole at the same depth.
static BCDigest pc_key(const PCObject &o) {
    auto &keys = o.kind == 1 ? pc_row_keys : o.kind == 3 ? pc_compose_keys : pc_whole_keys;
    auto &state = o.kind == 1 ? pc_row_key_state : o.kind == 3 ? pc_compose_key_state : pc_whole_key_state;
    if (state.at(o.id) == 2)
        return keys.at(o.id);
    if (state.at(o.id))
        throw std::runtime_error("preparation cache cyclic recipe");
    state[o.id] = 1;
    auto key = pc_uncached_key(o);
    keys[o.id] = key;
    state[o.id] = 2;
    pc_key_count++;
    return key;
}
static void pc_key_plan(int n, bool reference) {
    if (!pc_mode)
        return;
    double begin = elapsed();
    for (int r = 0; r < int(rows.size()); r++)
        if (nodes[rows[r].source].d < n / 2 - 1)
            pc_key(pc_row_object(r));
    for (int w = 0; w < int(whole_jobs.size()); w++)
        if (nodes[whole_jobs[w].node].d < n / 2)
            pc_key(pc_whole_object(w));
    for (int c = 0; c < int(compose_jobs.size()); c++)
        if (nodes[compose_jobs[c].target].d < n / 2 - 1)
            pc_key(PCObject{3, c, {}});
    pc_cut_active = pc_cut_requested && pc_mode != 3 && !reference;
    pc_key_seconds = elapsed() - begin;
}
// Planning only tests the bound header. No payload is retained or trusted.
// If this test cuts dependencies, the execution MUST subsequently load and
// fully validate this file. A vanished file fails closed instead of running
// a fresh operator with missing dependencies.
static bool pc_cut_probe(const PCObject &o) {
    if (!pc_cut_active)
        return false;
    auto key = pc_key(o);
    BCFile f;
    std::string path = bc_directory + "/prep-" + bc_hex(key) + ".bin";
    f.fd = open(path.c_str(), O_RDONLY | O_NOFOLLOW);
    if (f.fd < 0) {
        if (errno == ENOENT)
            return false;
        throw std::runtime_error("preparation cut open");
    }
    struct stat st{};
    if (fstat(f.fd, &st) || !S_ISREG(st.st_mode) || st.st_size < 96)
        throw std::runtime_error("preparation cut file size");
    W magic = 0;
    BCDigest saved;
    f.transfer(&magic, 8, false);
    f.transfer(saved.data(), 32, false);
    if (magic != 0x4533323134504331ULL || saved != key)
        throw std::runtime_error("preparation cut header binding");
    if (o.kind == 1) {
        pc_row_required[o.id] = 1;
        pc_cut_rows++;
    } else {
        pc_whole_required[o.id] = 1;
        pc_cut_wholes++;
    }
    return true;
}
static bool pc_cut_row(int id) {
    return pc_cut_active && pc_cut_probe(pc_row_object(id));
}
static bool pc_cut_whole(int id) {
    return pc_cut_active && pc_cut_probe(pc_whole_object(id));
}
static bool pc_required(const PCObject &o) {
    return o.kind == 1 ? pc_row_required.at(o.id) : o.kind == 3 ? false : pc_whole_required.at(o.id);
}
static PCBody pc_capture(const PCObject &o) {
    PCBody b;
    if (o.kind == 1) {
        auto &r = rows[o.id];
        for (int j = 0; j < int(o.targets.size()); j++)
            for (auto &block : r.blocks)
                if (block.target == o.targets[j]) {
                    Matrix m;
                    m.r = nodes[block.target].q;
                    m.c = nodes[r.source].q;
                    m.v = std::move(block.A);
                    b.indices.push_back(j);
                    b.matrices.push_back(std::move(m));
                    break;
                }
        if (b.matrices.size() != r.blocks.size())
            throw std::runtime_error("preparation cache row coverage");
        r.blocks.clear();
    } else if (o.kind == 2)
        b.matrices.push_back(std::move(whole_jobs[o.id].value));
    else if (o.kind == 3)
        b.matrices.push_back(std::move(compose_jobs[o.id].value));
    else {
        auto &w = whole_jobs[o.id];
        b.indices = std::move(target_minor_pivots[w.node]);
        b.matrices.push_back(std::move(w.form.rows));
        b.diagonal = std::move(w.form.diagonal);
    }
    return b;
}
static void pc_install(const PCObject &o, PCBody b) {
    if (o.kind == 1) {
        auto &r = rows[o.id];
        if (!r.blocks.empty())
            throw std::runtime_error("preparation cache row already installed");
        for (size_t j = 0; j < b.matrices.size(); j++)
            r.blocks.push_back({o.targets.at(b.indices[j]), std::move(b.matrices[j].v)});
    } else if (o.kind == 2)
        whole_jobs[o.id].value = std::move(b.matrices[0]);
    else if (o.kind == 3)
        compose_jobs[o.id].value = std::move(b.matrices[0]);
    else {
        auto &w = whole_jobs[o.id];
        target_minor_pivots[w.node] = std::move(b.indices);
        w.form.rows = std::move(b.matrices[0]);
        w.form.diagonal = std::move(b.diagonal);
    }
}
static W pc_entries(const PCBody &b) {
    W n = b.diagonal.size();
    for (const auto &m : b.matrices)
        n += m.v.size();
    return n;
}
static W pc_size(const PCBody &b) {
    return 96 + 4 * W(b.indices.size()) + 16 * W(b.matrices.size()) + 2 * pc_entries(b);
}
static bool pc_equal(const PCBody &a, const PCBody &b) {
    if (a.indices != b.indices || a.diagonal != b.diagonal || a.matrices.size() != b.matrices.size())
        return false;
    for (size_t i = 0; i < a.matrices.size(); i++) {
        const auto &x = a.matrices[i];
        const auto &y = b.matrices[i];
        if (x.r != y.r || x.c != y.c || x.v != y.v)
            return false;
    }
    return true;
}
static BCDigest pc_digest(const BCDigest &key, const PCBody &b) {
    BCHash h;
    h.bytes(key.data(), 32);
    h.word(b.indices.size());
    h.bytes(b.indices.data(), 4 * b.indices.size());
    h.word(b.matrices.size());
    for (const auto &m : b.matrices) {
        h.word(m.r);
        h.word(m.c);
        h.bytes(m.v.data(), 4 * m.v.size());
    }
    h.word(b.diagonal.size());
    h.bytes(b.diagonal.data(), 4 * b.diagonal.size());
    return h.finish();
}
static W pc_index_limit(const PCObject &o) {
    if (o.kind == 1)
        return o.targets.size();
    if (o.kind == 4)
        return nodes[whole_jobs[o.id].node].q;
    return 0;
}
static std::pair<int, int> pc_shape(const PCObject &o, const PCBody &b, int i) {
    if (o.kind == 1)
        return {nodes[o.targets.at(b.indices.at(i))].q, nodes[rows[o.id].source].q};
    if (o.kind == 3) {
        const auto &c = compose_jobs[o.id];
        return {nodes[c.target].q, nodes[rows[c.row].source].q};
    }
    int q = nodes[whole_jobs[o.id].node].q;
    return {q, q};
}
static bool pc_load(const PCObject &o, const BCDigest &key, PCBody &b) {
    BCFile f;
    std::string path = bc_directory + "/prep-" + bc_hex(key) + ".bin";
    f.fd = open(path.c_str(), O_RDONLY | O_NOFOLLOW);
    if (f.fd < 0) {
        if (errno == ENOENT)
            return false;
        throw std::runtime_error("preparation cache open");
    }
    auto start = std::chrono::steady_clock::now();
    struct stat st{};
    if (fstat(f.fd, &st) || !S_ISREG(st.st_mode) || st.st_size < 96)
        throw std::runtime_error("preparation cache file size");
    W magic = 0;
    BCDigest saved;
    f.transfer(&magic, 8, false);
    f.transfer(saved.data(), 32, false);
    if (magic != 0x4533323134504331ULL || saved != key)
        throw std::runtime_error("preparation cache header binding");
    BCHash h;
    h.word(magic);
    h.bytes(key.data(), 32);
    auto word = [&]() {
        W v;
        f.transfer(&v, 8, false);
        h.word(v);
        return v;
    };
    W k = word();
    if (k > pc_index_limit(o) || (o.kind == 4 && k != pc_index_limit(o)))
        throw std::runtime_error("preparation cache index count");
    b.indices.resize(k);
    f.transfer(b.indices.data(), 4 * k, false);
    h.bytes(b.indices.data(), 4 * k);
    int limit = o.kind == 4 ? nodes[whole_jobs[o.id].node].D : int(o.targets.size());
    std::set<int> seen;
    for (int i : b.indices)
        if (i < 0 || i >= limit || !seen.insert(i).second)
            throw std::runtime_error("preparation cache index range");
    if (o.kind == 1 && !std::is_sorted(b.indices.begin(), b.indices.end()))
        throw std::runtime_error("preparation cache row order");
    W count = word();
    if (count != (o.kind == 1 ? k : 1))
        throw std::runtime_error("preparation cache matrix count");
    b.matrices.resize(count);
    for (size_t i = 0; i < count; i++) {
        auto bounds = pc_shape(o, b, i);
        W r = word(), c = word();
        if (c != W(bounds.second) || (o.kind == 4 ? r > W(bounds.first) : r != W(bounds.first)))
            throw std::runtime_error("preparation cache matrix shape");
        auto &m = b.matrices[i];
        m.r = int(r);
        m.c = int(c);
        m.v.resize(r * c);
        bc_transfer_values(f, h, m.v, false);
    }
    k = word();
    W expected = o.kind == 4 ? b.matrices[0].r : 0;
    if (k != expected)
        throw std::runtime_error("preparation cache diagonal shape");
    b.diagonal.resize(k);
    bc_transfer_values(f, h, b.diagonal, false);
    for (U x : b.diagonal)
        if (!x)
            throw std::runtime_error("preparation cache zero factor norm");
    f.transfer(saved.data(), 32, false);
    if (h.finish() != saved)
        throw std::runtime_error("preparation cache checksum");
    if (W(st.st_size) != pc_size(b))
        throw std::runtime_error("preparation cache trailing bytes");
    pc_hits[o.kind]++;
    pc_values[o.kind] += pc_entries(b);
    pc_read_ns[o.kind] +=
        std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - start)
            .count();
    return true;
}
static void pc_store(const PCObject &o, const BCDigest &key, PCBody &b) {
    auto start = std::chrono::steady_clock::now();
    W size = pc_size(b);
    {
        std::lock_guard<std::mutex> guard(bc_mutex);
        if (size > bc_limit - bc_used)
            throw std::runtime_error("preparation cache disk budget");
        bc_used += size;
    }
    std::string final = bc_directory + "/prep-" + bc_hex(key) + ".bin";
    BCFile f;
    f.temporary = final + ".part-" + std::to_string(getpid()) + "-" + std::to_string(o.kind) + "-" +
                  std::to_string(o.id);
    f.fd = open(f.temporary.c_str(), O_CREAT | O_EXCL | O_WRONLY | O_NOFOLLOW, 0600);
    if (f.fd < 0) {
        f.temporary.clear();
        throw std::runtime_error("preparation cache exclusive create");
    }
    BCHash h;
    auto word = [&](W v) {
        f.transfer(&v, 8, true);
        h.word(v);
    };
    word(0x4533323134504331ULL);
    auto copy = key;
    f.transfer(copy.data(), 32, true);
    h.bytes(key.data(), 32);
    word(b.indices.size());
    f.transfer(b.indices.data(), 4 * b.indices.size(), true);
    h.bytes(b.indices.data(), 4 * b.indices.size());
    word(b.matrices.size());
    for (auto &m : b.matrices) {
        word(m.r);
        word(m.c);
        bc_transfer_values(f, h, m.v, true);
    }
    word(b.diagonal.size());
    bc_transfer_values(f, h, b.diagonal, true);
    auto digest = h.finish();
    f.transfer(digest.data(), 32, true);
    if (close(f.fd)) {
        f.fd = -1;
        throw std::runtime_error("preparation cache close");
    }
    f.fd = -1;
    if (link(f.temporary.c_str(), final.c_str()))
        throw std::runtime_error("preparation cache publish without overwrite");
    unlink(f.temporary.c_str());
    f.temporary.clear();
    pc_writes[o.kind]++;
    pc_write_ns[o.kind] +=
        std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - start)
            .count();
}
template <class F> static void pc_run(const PCObject &o, F fresh) {
    if (!pc_mode) {
        fresh();
        return;
    }
    auto key = pc_key(o);
    PCBody body;
    bool persist = o.kind != 3 || pc_cache_composed;
    if (persist && pc_load(o, key, body)) {
        // An independent upper-basis control also needs the canonical whole value
        // produced as a side effect of target_minor_build, not just its factor.
        if (pc_mode == 3 || (o.kind == 4 && target_minor_reference)) {
            fresh();
            auto actual = pc_capture(o);
            if (!pc_equal(actual, body))
                throw std::runtime_error("preparation cache fresh comparison");
            pc_compared[o.kind] += pc_entries(body);
            body = std::move(actual);
        } else if (o.kind == 4) {
            target_minor_count++;
            const auto &z = nodes[whole_jobs[o.id].node];
            if (!target_minor_reference)
                target_minor_basis_avoided += W(z.D) * z.q;
        }
    } else {
        if (pc_required(o))
            throw std::runtime_error("preparation cut required file missing");
        if (persist)
            pc_misses[o.kind]++;
        else
            pc_uncached[o.kind]++;
        fresh();
        body = pc_capture(o);
        if (persist && pc_mode == 1)
            pc_store(o, key, body);
    }
    auto fp = pc_digest(key, body);
    pc_install(o, std::move(body));
    if (o.kind == 1) {
        pc_row_fp[o.id] = fp;
        pc_row_ready[o.id] = 1;
    } else if (o.kind == 3) {
        pc_compose_fp[o.id] = fp;
        pc_compose_ready[o.id] = 1;
    } else {
        pc_whole_fp[o.id] = fp;
        pc_whole_ready[o.id] = 1;
    }
}
static void pc_local(int id) {
    PCObject o{1, id, pc_mode ? pc_targets(id) : std::vector<int>{}};
    pc_run(o, [&]() { local(id); });
}
static void pc_whole(int id) {
    bool target = target_minor_active[whole_jobs[id].node];
    PCObject o{target ? 4 : 2, id, {}};
    pc_run(o, [&]() {
        if (target)
            target_minor_build(id);
        else
            profile_build_whole(id);
    });
}
static void pc_composed(int id) {
    pc_run(PCObject{3, id, {}}, [&]() { profile_build_composed(id); });
}
static void pc_output(std::ostream &out) {
    out << ",\"preparation_cut_active\":" << (pc_cut_active ? "true" : "false")
        << ",\"preparation_cut_rows\":" << pc_cut_rows << ",\"preparation_cut_wholes\":" << pc_cut_wholes
        << ",\"preparation_recipe_count\":" << pc_key_count
        << ",\"preparation_recipe_seconds\":" << pc_key_seconds;
    out << ",\"preparation_cache_mode\":" << pc_mode
        << ",\"preparation_cache_composed\":" << (pc_cache_composed ? "true" : "false")
        << ",\"preparation_cache\":[";
    for (int k = 1; k <= 4; k++) {
        if (k > 1)
            out << ',';
        out << "{\"kind\":" << k << ",\"hits\":" << pc_hits[k] << ",\"misses\":" << pc_misses[k]
            << ",\"writes\":" << pc_writes[k] << ",\"uncached\":" << pc_uncached[k]
            << ",\"loaded_entries\":" << pc_values[k] << ",\"compared_entries\":" << pc_compared[k]
            << ",\"read_worker_seconds\":" << pc_read_ns[k].load() / 1.e9
            << ",\"write_worker_seconds\":" << pc_write_ns[k].load() / 1.e9 << '}';
    }
    out << ']';
}
