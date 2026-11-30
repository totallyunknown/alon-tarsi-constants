// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Locate an output branch once instead of scanning every live owner.
// No change to the GT gate, its normalization, or the selected coordinates.
static bool direct_end_gate = true, verify_direct_end_gate = false;
struct EndGateStats {
    W calls = 0, outputs = 0, old_comparisons = 0, queries = 0, assignments = 0, checks = 0, entries = 0;
};
static thread_local EndGateStats end_gate_stats;
static std::atomic<W> end_gate_calls{0}, end_gate_outputs{0}, end_gate_old_comparisons{0},
    end_gate_queries{0}, end_gate_assignments{0}, end_gate_checks{0}, end_gate_entries{0};
static Matrix assemble_end_gate(const Node &s, const std::vector<SelectedLocation> &locs,
                                const std::vector<int> &group, int zid, std::vector<int> &owner, bool direct,
                                bool record) {
    const Node &zeta = nodes[zid];
    int d = s.d;
    Matrix C(locs.size(), locs.size());
    std::vector<U> scale_values(locs.size());
    if (shared_gate_scales)
        for (int lam : group)
            scale_values[lam] = mul(locs[lam].outer_scale, common_gate_scales.at({locs[lam].rid, zid}));
    if (direct)
        for (int lam : group) {
            int branch = locs[lam].branch;
            if (owner.at(branch) != -1)
                throw std::runtime_error("duplicate end gate output branch");
            owner[branch] = lam;
        }
    W outputs = 0, queries = 0, assignments = 0;
    for (int eta : group) {
        const Node &en = nodes[s.branches[locs[eta].branch].id];
        U ratio = shared_gate_scales ? locs[eta].embedding : embedding_ratio(s.nu, en.nu, d);
        const auto &values = gate(s.nu, en.nu, zeta.nu, d, 1);
        outputs += values.size();
        auto assign = [&](int lam, U value) {
            auto br = s.branches[locs[lam].branch];
            const Node &ln = nodes[br.id];
            U scale = shared_gate_scales ? scale_values[lam]
                                         : mul(br.factor, mul(context_scale(s.nu, ln.nu, d, d),
                                                              mul(context_scale(ln.nu, zeta.nu, d, d - 1),
                                                                  norm_factor(ln.nu, zeta.nu, d))));
            C.v[W(lam) * C.c + eta] = mul(scale, mul(ratio, value));
            assignments++;
        };
        for (auto g : values) {
            if (direct) {
                queries++;
                auto it = s.where.find(g.first);
                if (it != s.where.end()) {
                    int lam = owner[it->second];
                    if (lam >= 0)
                        assign(lam, g.second);
                }
            } else
                for (int lam : group)
                    if (g.first == nodes[s.branches[locs[lam].branch].id].nu)
                        assign(lam, g.second);
        }
    }
    if (direct)
        for (int lam : group)
            owner[locs[lam].branch] = -1;
    if (record) {
        end_gate_stats.calls++;
        end_gate_stats.outputs += outputs;
        end_gate_stats.old_comparisons += outputs * group.size();
        end_gate_stats.queries += queries;
        end_gate_stats.assignments += assignments;
    }
    return C;
}
static Matrix build_end_gate(const Node &s, const std::vector<SelectedLocation> &locs,
                             const std::vector<int> &group, int zid, std::vector<int> &owner) {
    Matrix C = assemble_end_gate(s, locs, group, zid, owner, direct_end_gate, true);
    if (verify_direct_end_gate) {
        Matrix old = assemble_end_gate(s, locs, group, zid, owner, false, false);
        if (C.v != old.v)
            throw std::runtime_error("direct end gate matrix versus parent scan");
        end_gate_stats.checks++;
        end_gate_stats.entries += C.v.size();
    }
    return C;
}
static void collect_end_gate_stats() {
    end_gate_calls += end_gate_stats.calls;
    end_gate_outputs += end_gate_stats.outputs;
    end_gate_old_comparisons += end_gate_stats.old_comparisons;
    end_gate_queries += end_gate_stats.queries;
    end_gate_assignments += end_gate_stats.assignments;
    end_gate_checks += end_gate_stats.checks;
    end_gate_entries += end_gate_stats.entries;
}
static void end_gate_config() {
    if (const char *p = std::getenv("AT_JACKSON_DIRECT_END_GATE")) {
        int value = std::stoi(p);
        if (value < 0 || value > 1)
            throw std::runtime_error("direct end gate configuration");
        direct_end_gate = value;
    }
    verify_direct_end_gate = std::getenv("AT_JACKSON_VERIFY_DIRECT_END_GATE") != nullptr;
    if (verify_direct_end_gate && !direct_end_gate)
        throw std::runtime_error("end gate verification requires direct assembly");
}
static void end_gate_output(std::ostream &out) {
    out << ",\"direct_end_gate\":" << (direct_end_gate ? "true" : "false")
        << ",\"end_gate_calls\":" << end_gate_calls << ",\"end_gate_outputs\":" << end_gate_outputs
        << ",\"end_gate_old_comparisons\":" << end_gate_old_comparisons
        << ",\"end_gate_queries\":" << end_gate_queries
        << ",\"end_gate_assignments\":" << end_gate_assignments << ",\"end_gate_checks\":" << end_gate_checks
        << ",\"end_gate_entries\":" << end_gate_entries;
}
