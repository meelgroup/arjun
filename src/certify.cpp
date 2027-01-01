/*
 Arjun

 Copyright (c) 2020, Mate Soos and Kuldeep S. Meel. All rights reserved.

 Permission is hereby granted, free of charge, to any person obtaining a copy
 of this software and associated documentation files (the "Software"), to deal
 in the Software without restriction, including without limitation the rights
 to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
 copies of the Software, and to permit persons to whom the Software is
 furnished to do so, subject to the following conditions:

 The above copyright notice and this permission notice shall be included in
 all copies or substantial portions of the Software.

 THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
 IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
 FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
 AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
 LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
 OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
 THE SOFTWARE.
 */

#include "certify.h"
#include "cms_log.h"
#include "constants.h"
#include "time_mem.h"

#include <algorithm>
#include <cadical.hpp>
#include <functional>
#include <iomanip>
#include <map>
#include <numeric>
#include <set>
#include <tracer.hpp>
#include <utility>

using namespace ArjunInt;
using namespace ArjunNS;
using CMSat::Lit;
using std::string;
using std::vector;

StepLog::StepLog(string _fname) : fname(std::move(_fname)) {}
StepLog::~StepLog() {
    if (file) { fclose(file); remove(fname.c_str()); }
}

void StepLog::put(uint64_t n) {
    for (; n > 0x7f; n >>= 7) buf += (char)(0x80 | (n & 0x7f));
    buf += (char)n;
}

void StepLog::add(const uint64_t id, const vector<int>& cl, const vector<uint64_t>& hints) {
    if (step_at.empty()) first_id = id;
    release_assert(id == first_id + step_at.size());
    step_at.push_back(size + buf.size());
    put(cl.size());
    for (const auto& l : cl) put(2 * (uint64_t)std::abs(l) + (l < 0));
    put(hints.size());
    for (const auto& h : hints) put(id - h);
    if (buf.size() < (1U << 20)) return;
    if (!file) file = fopen(fname.c_str(), "wb");
    size += buf.size();
    if (file) fwrite(buf.data(), 1, buf.size(), file);
    buf.clear();
}

bool StepLog::finish(ProofFormat& out, vector<uint64_t>& ids) {
    if (!file) file = fopen(fname.c_str(), "wb");
    if (!file) return false;
    fwrite(buf.data(), 1, buf.size(), file);
    if (fflush(file) || ferror(file)) return false;
    {
        const MappedFile in(fname);
        if (in.size != size + buf.size()) return false;
        vector<uint64_t> new_id(step_at.size(), 0); // 1: needed, not known yet
        auto need = [&](const uint64_t id) { if (id >= first_id) new_id[id - first_id] = 1; };
        if (!step_at.empty()) for (const auto& id : ids) need(id);
        for (size_t i = step_at.size(); i-- > 0;) {
            if (!new_id[i]) continue;
            size_t at = step_at[i];
            for (uint64_t n = in.number(at); n > 0; n--) (void)in.number(at);
            for (uint64_t n = in.number(at); n > 0; n--) need(first_id + i - in.number(at));
        }
        uint64_t next = first_id;
        auto now = [&](const uint64_t id) { return id < first_id ? id : new_id[id - first_id]; };
        vector<int> cl;
        vector<uint64_t> hints;
        for (size_t i = 0; i < step_at.size(); i++) {
            if (!new_id[i]) continue;
            new_id[i] = next++;
            size_t at = step_at[i];
            cl.clear();
            for (uint64_t n = in.number(at); n > 0; n--) {
                const uint64_t l = in.number(at);
                cl.push_back(l & 1 ? -(int)(l / 2) : (int)(l / 2));
            }
            hints.clear();
            for (uint64_t n = in.number(at); n > 0; n--) hints.push_back(now(first_id + i - in.number(at)));
            out.step(new_id[i], cl, hints);
        }
        if (!step_at.empty()) for (auto& id : ids) id = now(id);
    }
    fclose(file);
    file = nullptr;
    remove(fname.c_str());
    buf.clear();
    step_at.clear();
    size = 0;
    return true;
}

// Keeps what CaDiCaL derives, and writes only what a proved clause needs
struct ArjunInt::CadicalProver : CaDiCaL::Tracer {
    struct Step { uint64_t id = 0; vector<int> cl; vector<int64_t> hints; };

    CadicalProver(ImpliedProver& _p, const bool _use_defs) : p(_p), use_defs(_use_defs) {
        for (const char* o : {"elim", "fastelim", "block", "cover", "condition", "factor", "lucky", "luckyassumptions",
                "inprobing", "congruence", "sweep", "walk", "warmup"}) solver.set(o, 0);
        solver.connect_proof_tracer(this, true);
    }
    ~CadicalProver() override { solver.disconnect_proof_tracer(this); }

    void add_original_clause(int64_t id, bool, const vector<int>&, bool restored) override {
        if (!restored) steps[id].id = given_id;
    }
    void add_derived_clause(int64_t id, bool, int witness, const vector<int>& cl, const vector<int64_t>& hints) override {
        release_assert(witness == 0 && "only implied clauses can be proved");
        steps[id] = {0, cl, hints};
    }
    void add_assumption_clause(int64_t id, const vector<int>& cl, const vector<int64_t>& hints) override {
        steps[id] = {0, cl, hints};
    }
    void conclude_unsat(CaDiCaL::ConclusionType, const vector<int64_t>& ids) override { conclusion = ids; }

    // The IDs in our proof of clauses that show cl, none if it does not follow, or, with unknown set, at the limit
    vector<uint64_t> prove(const vector<int>& cl, const int max_confl, bool& unknown) {
        for (; num_given < p.cls.size(); num_given++) {
            const auto& c = p.cls[num_given];
            if (!use_defs && p.gate_of[num_given]) continue;
            given_id = c.id;
            for (uint32_t i = 0; i < c.size; i++) solver.add(p.lits[c.start + i]);
            solver.add(0);
        }
        for (const auto& l : cl) solver.assume(-l);
        conclusion.clear();
        if (max_confl >= 0) solver.limit("conflicts", max_confl);
        const int ret_solve = solver.solve();
        unknown = ret_solve == 0;
        if (ret_solve != 20) return {};
        solver.conclude();
        vector<uint64_t> ret;
        for (const auto& id : conclusion) ret.push_back(write(id));
        return ret;
    }

private:
    uint64_t write(const int64_t root) {
        vector<int64_t> todo{root};
        while (!todo.empty()) {
            auto& s = steps.at(todo.back());
            if (s.id) { todo.pop_back(); continue; }
            const size_t before = todo.size();
            for (const auto& h : s.hints) if (!steps.at(h).id) todo.push_back(h);
            if (todo.size() > before) continue;
            vector<uint64_t> hints;
            for (const auto& h : s.hints) hints.push_back(steps.at(h).id);
            s.id = p.write_step(s.cl, hints);
            s.cl = {};
            s.hints = {};
            todo.pop_back();
        }
        return steps.at(root).id;
    }

    ImpliedProver& p;
    const bool use_defs;
    CaDiCaL::Solver solver;
    size_t num_given = 0;
    uint64_t given_id = 0;
    std::unordered_map<int64_t, Step> steps;
    vector<int64_t> conclusion;
};

ImpliedProver::ImpliedProver(StepLog& _steps, const uint32_t num_vars) : steps(_steps), watches(2 * ((size_t)num_vars + 1)), gate_watches(watches.size()),
    vals(num_vars + 1, 0), reason(num_vars + 1, no_reason), trail_pos(num_vars + 1, 0), unit_id(num_vars + 1, 0),
    gates(num_vars + 1), cls_of_gate(num_vars + 1), near(num_vars + 1, 0), near_cls(num_vars + 1), seen(num_vars + 1, 0) {}
ImpliedProver::~ImpliedProver() = default;

size_t ImpliedProver::ClauseHash::operator()(const vector<int>& cl) const {
    uint64_t h = cl.size();
    for (const auto& l : cl) h = (h ^ (uint64_t)(int64_t)l) * 0x9E3779B97F4A7C15ULL, h ^= h >> 29;
    return h;
}

bool ImpliedProver::normalize(vector<int>& cl) {
    std::sort(cl.begin(), cl.end(), [](int a, int b) { return std::abs(a) != std::abs(b) ? std::abs(a) < std::abs(b) : a < b; });
    cl.erase(std::unique(cl.begin(), cl.end()), cl.end());
    for (size_t i = 1; i < cl.size(); i++) if (cl[i] == -cl[i-1]) return false;
    return true;
}

uint64_t ImpliedProver::write_step(const vector<int>& cl, const vector<uint64_t>& hints) {
    const uint64_t id = next_id++;
    steps.add(id, cl, hints);
    return id;
}

void ImpliedProver::enqueue(const int l, const uint32_t from) {
    const int v = std::abs(l);
    vals[v] = l > 0 ? 1 : -1;
    reason[v] = from;
    trail_pos[v] = trail.size();
    trail.push_back(l);
}

uint32_t ImpliedProver::propagate() {
    while (qhead < trail.size()) {
        const int f = -trail[qhead++];
        uint32_t confl = only_hints ? no_reason : propagate_watches(watches, f);
        if (confl == no_reason) confl = only_near ? propagate_near(std::abs(f)) : propagate_watches(gate_watches, f);
        if (confl != no_reason) return confl;
    }
    return no_reason;
}

uint32_t ImpliedProver::propagate_watches(vector<vector<Watch>>& all, const int f) {
    auto& ws = all[idx(f)];
    size_t j = 0;
    for (size_t i = 0; i < ws.size(); i++) {
        const Watch w = ws[i];
        if (val(w.blocker) > 0) { ws[j++] = w; continue; }
        int* c = &lits[cls[w.cl].start];
        const uint32_t size = cls[w.cl].size;
        if (c[0] == f) std::swap(c[0], c[1]);
        if (val(c[0]) > 0) { ws[j++] = {w.cl, c[0]}; continue; }
        uint32_t k = 2;
        while (k < size && val(c[k]) < 0) k++;
        if (k < size) {
            std::swap(c[1], c[k]);
            all[idx(c[1])].push_back({w.cl, c[0]});
            continue;
        }
        ws[j++] = w;
        if (val(c[0]) < 0) {
            while (++i < ws.size()) ws[j++] = ws[i];
            ws.resize(j);
            return w.cl;
        }
        enqueue(c[0], w.cl);
    }
    ws.resize(j);
    return no_reason;
}

// Does not touch the order of the literals: the watches of these clauses are not looked at
uint32_t ImpliedProver::propagate_near(const int v) {
    for (const auto& at : near_cls[v]) {
        int unit = 0;
        bool open = false;
        for (uint32_t i = 0; i < cls[at].size && !open; i++) {
            const int l = lits[cls[at].start + i];
            if (val(l) < 0) continue;
            open = val(l) > 0 || unit;
            unit = l;
        }
        if (open) continue;
        if (!unit) return at;
        enqueue(unit, at);
    }
    return no_reason;
}

void ImpliedProver::undo(const size_t to) {
    while (trail.size() > to) { vals[std::abs(trail.back())] = 0; trail.pop_back(); }
    qhead = to;
}

// An input of an AND that is false, but none of its inputs is yet. Looks at the definitions of the variables of cl, first at
// the one that uses the others: that is the one that was eliminated
int ImpliedProver::find_split(const vector<int>& cl) const {
    vector<int> roots;
    for (const auto& l : cl) if (gates[std::abs(l)].a && !gates[std::abs(l)].b) roots.push_back(std::abs(l));
    std::sort(roots.begin(), roots.end(), [&](int a, int b) { return gates[a].order < gates[b].order; });
    int max_nodes = 10000;
    vector<int> todo;
    while (!roots.empty()) {
        todo.assign(1, std::abs(gates[roots.back()].a));
        roots.pop_back();
        while (!todo.empty() && max_nodes-- > 0) {
            const int v = todo.back();
            todo.pop_back();
            const auto& g = gates[v];
            if (!g.b || !vals[v]) continue;
            if (vals[v] < 0 && !val(g.a) && !val(g.b)) return g.a;
            if (vals[v] > 0 || val(g.a) < 0) todo.push_back(std::abs(g.a));
            if (vals[v] > 0 || val(g.a) >= 0) todo.push_back(std::abs(g.b));
        }
    }
    return 0;
}

uint32_t ImpliedProver::refute(vector<int>& cl, int& max_splits) {
    uint32_t confl;
    while ((confl = propagate()) == no_reason) {
        const int l = max_splits-- > 0 ? find_split(cl) : 0;
        if (!l) return no_reason;
        const size_t before = trail.size();
        cl.push_back(l);
        enqueue(-l, no_reason);
        const uint32_t c = refute(cl, max_splits);
        if (c == no_reason) return no_reason;
        const auto hints = hints_of(c, cl);
        undo(before);
        // only a reason, prove() removes it
        cls.push_back({lits.size(), (uint32_t)cl.size(), write_step(cl, hints)});
        lits.insert(lits.end(), cl.begin(), cl.end());
        cl.pop_back();
        enqueue(l, cls.size() - 1);
    }
    return confl;
}

// Without assumptions: each new unit becomes a step, so that later hints need only that one
void ImpliedProver::propagate_top() {
    size_t done = trail.size();
    while (done > 0 && !unit_id[std::abs(trail[done-1])]) done--;
    const uint32_t confl = propagate();
    auto false_hints = [&](const uint32_t at, const int except) {
        vector<uint64_t> hints;
        for (uint32_t i = 0; i < cls[at].size; i++) {
            const int l = lits[cls[at].start + i];
            if (l != except) hints.push_back(unit_id[std::abs(l)]);
        }
        hints.push_back(cls[at].id);
        return hints;
    };
    for (; done < trail.size(); done++) {
        const int l = trail[done];
        const uint32_t r = reason[std::abs(l)];
        unit_id[std::abs(l)] = cls[r].size == 1 ? cls[r].id : write_step({l}, false_hints(r, l));
    }
    if (confl != no_reason) empty_id = write_step({}, false_hints(confl, 0));
}

void ImpliedProver::attach(const vector<int>& cl, const uint64_t id, const int gate) {
    if (empty_id) return;
    if (cl.empty()) { empty_id = id; return; }
    const uint32_t at = cls.size();
    cls.push_back({lits.size(), (uint32_t)cl.size(), id});
    gate_of.push_back(gate);
    if (gate) cls_of_gate[gate].push_back(at);
    lits.insert(lits.end(), cl.begin(), cl.end());
    int* c = &lits[cls[at].start];
    std::stable_partition(c, c + cl.size(), [&](int l) { return val(l) >= 0; });
    if (cl.size() > 1) {
        auto& ws = gate ? gate_watches : watches;
        ws[idx(c[0])].push_back({at, c[1]});
        ws[idx(c[1])].push_back({at, c[0]});
    }
    if (val(c[0]) < 0) {
        vector<uint64_t> hints;
        for (const auto& l : cl) hints.push_back(unit_id[std::abs(l)]);
        hints.push_back(id);
        empty_id = write_step({}, hints);
    } else if (val(c[0]) == 0 && (cl.size() == 1 || val(c[1]) < 0)) {
        enqueue(c[0], at);
        propagate_top();
    }
}

void ImpliedProver::add_given(vector<int> cl, const int gate) {
    const uint64_t id = next_id++;
    if (!normalize(cl)) return;
    if (have.emplace(cl, id).second) given.push_back({std::move(cl), id, gate});
}

vector<uint64_t> ImpliedProver::hints_of(const uint32_t confl, const vector<int>& cl) {
    vector<int> vars;
    auto mark = [&](const uint32_t at) {
        for (uint32_t i = 0; i < cls[at].size; i++) {
            const int v = std::abs(lits[cls[at].start + i]);
            if (!seen[v]) { seen[v] = 1; vars.push_back(v); }
        }
    };
    for (const auto& l : cl) seen[std::abs(l)] = 2;
    mark(confl);
    for (size_t i = 0; i < vars.size(); i++) if (!unit_id[vars[i]]) mark(reason[vars[i]]);
    std::sort(vars.begin(), vars.end(), [&](int a, int b) { return trail_pos[a] < trail_pos[b]; });
    vector<uint64_t> hints;
    for (const auto& v : vars) { hints.push_back(unit_id[v] ? unit_id[v] : cls[reason[v]].id); seen[v] = 0; }
    for (const auto& l : cl) seen[std::abs(l)] = 0;
    hints.push_back(cls[confl].id);
    return hints;
}

void ImpliedProver::set_near(const vector<int>& cl) {
    near_now++;
    for (const auto& v : near_vars) near_cls[v].clear();
    near_vars.clear();
    vector<int> todo;
    for (const auto& l : cl) if (gates[std::abs(l)].a) todo.push_back(std::abs(l));
    while (!todo.empty()) {
        const int v = todo.back();
        todo.pop_back();
        if (near[v] == near_now) continue;
        near[v] = near_now;
        for (const auto& at : cls_of_gate[v]) for (uint32_t i = 0; i < cls[at].size; i++) {
            const int in = std::abs(lits[cls[at].start + i]);
            if (near_cls[in].empty()) near_vars.push_back(in);
            near_cls[in].push_back(at);
        }
        for (const int in : {std::abs(gates[v].a), std::abs(gates[v].b)}) if (in && gates[in].b) todo.push_back(in);
    }
}

vector<uint64_t> ImpliedProver::hints_by_cases(vector<int>& cl) {
    const size_t top = trail.size(), num_cls = cls.size(), num_lits = lits.size(), size = cl.size();
    for (const auto& l : cl) if (val(l) == 0) enqueue(-l, no_reason);
    int max_splits = only_near ? 1000 : 100;
    const uint32_t confl = refute(cl, max_splits);
    cl.resize(size);
    vector<uint64_t> hints;
    if (confl != no_reason) {
        hints = hints_of(confl, cl);
        if (cls.size() > num_cls) stats.split++;
    }
    undo(top);
    cls.resize(num_cls);
    lits.resize(num_lits);
    return hints;
}

// Not in add_given(), as this can write steps, whose IDs come after those of the given clauses
void ImpliedProver::attach_given() {
    for (const auto& g : given) attach(g.cl, g.id, g.gate);
    given.clear();
}

uint64_t ImpliedProver::find(vector<int> cl) {
    attach_given();
    if (!normalize(cl)) return 0;
    if (cl.size() == 1 && val(cl[0]) > 0) return unit_id[std::abs(cl[0])];
    const auto it = have.find(cl);
    return it == have.end() ? 0 : it->second;
}

uint64_t ImpliedProver::replay(vector<int> cl, const vector<Hint>& hints) {
    attach_given();
    if (!normalize(cl)) return 0;
    if (const auto it = have.find(cl); it != have.end()) { stats.given++; return it->second; }
    vector<uint64_t> used;
    vector<int> set;
    auto assign = [&](const int l) { replay_vals[std::abs(l)] = l > 0 ? 1 : -1; set.push_back(l); };
    replay_vals.resize(vals.size(), 0);
    for (const auto& l : cl) assign(-l);
    bool confl = false;
    for (const auto& h : hints) {
        int unit = 0;
        bool useless = false;
        for (const auto& l : *h.cl) {
            const int v = l > 0 ? replay_vals[l] : -replay_vals[-l];
            if (v < 0 || l == unit) continue;
            if (v > 0 || unit) { useless = true; break; }
            unit = l;
        }
        if (useless) continue;
        used.push_back(h.id);
        if (!unit) { confl = true; break; }
        assign(unit);
    }
    for (const auto& l : set) replay_vals[std::abs(l)] = 0;
    if (!confl) return 0;
    stats.replayed++;
    const uint64_t id = write_step(cl, used);
    have.emplace(cl, id);
    attach(cl, id);
    return id;
}

uint64_t ImpliedProver::prove_eliminated(vector<int> cl, const vector<Hint>& from) {
    attach_given();
    if (empty_id || !normalize(cl)) return 0;
    if (const auto it = have.find(cl); it != have.end()) { stats.given++; return it->second; }
    if (std::any_of(cl.begin(), cl.end(), [&](const int l) { return val(l) > 0; })) return 0;
    set_near(cl);
    const size_t num_cls = cls.size(), num_lits = lits.size();
    for (const auto& h : from) {
        for (const auto& l : *h.cl) {
            const int v = std::abs(l);
            if (near_cls[v].empty()) near_vars.push_back(v);
            near_cls[v].push_back(cls.size());
        }
        cls.push_back({lits.size(), (uint32_t)h.cl->size(), h.id});
        lits.insert(lits.end(), h.cl->begin(), h.cl->end());
    }
    only_near = only_hints = true;
    const auto hints = hints_by_cases(cl);
    only_near = only_hints = false;
    cls.resize(num_cls);
    lits.resize(num_lits);
    if (hints.empty()) return 0;
    stats.eliminated++;
    const uint64_t id = write_step(cl, hints);
    have.emplace(cl, id);
    attach(cl, id);
    return id;
}

uint64_t ImpliedProver::prove(vector<int> cl, const int max_confl, bool& unknown, const bool use_defs) {
    unknown = false;
    attach_given();
    release_assert(normalize(cl));
    if (const auto it = have.find(cl); it != have.end()) { stats.given++; return it->second; }

    vector<uint64_t> hints;
    if (empty_id) hints = {empty_id};
    else {
        for (const auto& l : cl) if (val(l) > 0) { hints = {unit_id[std::abs(l)]}; break; }
    }
    if (hints.empty()) {
        only_near = num_gates > 0;
        if (only_near) set_near(cl);
        hints = hints_by_cases(cl);
        if (only_near) {
            only_near = false;
            if (!hints.empty()) stats.near++;
            else if (max_confl == 0) hints = hints_by_cases(cl); // a search does this, too
        }
    }
    if (!hints.empty()) stats.propagated++;
    else {
        if (max_confl == 0) { unknown = true; return 0; }
        auto& prover = use_defs ? cadical : cadical_no_defs;
        if (!prover) prover = std::make_unique<CadicalProver>(*this, use_defs);
        hints = prover->prove(cl, max_confl, unknown);
        if (hints.empty()) return 0;
        stats.solved++;
    }
    const uint64_t id = write_step(cl, hints);
    have.emplace(cl, id);
    attach(cl, id);
    return id;
}

namespace {

int to_int(const Lit l) { return l.sign() ? -(int)l.var() - 1 : (int)l.var() + 1; }

// The output, over the variables of the input: clauses, and what defines the other variables
class Output {
public:
    Output(const SimplifiedCNF& _cnf, bool unsat);
    bool ok() const { return err.empty(); }
    // Writes the definitions, gives the clauses they stand for
    vector<vector<int>> write_defs(ProofFormat& out);

    string err;
    Arjun::Certified r;
    // Variables outside of the projection, and the literal in the clauses that is a function for them. Mostly an equivalence
    vector<std::pair<int, int>> maybe_equal;
    uint32_t num_vars;

private:
    struct Def { int lit = 0; const aig_lit* aig = nullptr; };
    void add_classes();
    void write_def(uint32_t v, ProofFormat& out);
    int node_lit(const aig_lit& a);

    const SimplifiedCNF& cnf;
    std::map<uint32_t, Def> defs;
    std::map<uint64_t, int> node_of; // by AIG nid
    int true_lit = 0;
    vector<vector<int>> def_cls;
};

Output::Output(const SimplifiedCNF& _cnf, const bool unsat) : num_vars(_cnf.get_orig_num_vars()), cnf(_cnf) {
    if (unsat) r.cls.push_back({});
    else add_classes();
}

void Output::add_classes() {
    const auto& proj = cnf.get_orig_sampl_vars();
    auto classes = cnf.get_new_to_orig_var_list();
    std::map<uint32_t, uint32_t> new_of;
    for (auto it = classes.begin(); it != classes.end();) {
        if (it->first >= cnf.nVars()) { it = classes.erase(it); continue; }
        for (const auto& l : it->second) new_of[l.var()] = it->first;
        ++it;
    }
    for (uint32_t v = 0; v < num_vars; v++) {
        const auto& d = cnf.get_def(v);
        if (new_of.count(v) || d == nullptr) continue;
        // for the others the literal is only a function that works, not an equivalence
        if (d->type == AIGT::t_lit && proj.count(v)) {
            if (const auto it = new_of.find(d->var); it != new_of.end()) {
                auto& c = classes[it->second];
                const auto same = std::find_if(c.begin(), c.end(), [&](const Lit l) { return l.var() == d->var; });
                release_assert(same != c.end());
                c.push_back(Lit(v, same->sign() != d.neg));
                new_of[v] = it->second;
                continue;
            }
        }
        if (d->type == AIGT::t_const && proj.count(v)) r.cls.push_back({d.neg ? -(int)v - 1 : (int)v + 1});
        else if (proj.count(v)) { err = "projection variable " + std::to_string(v + 1) + " was eliminated"; return; }
        else defs[v].aig = &d;
    }

    vector<int> rep(cnf.nVars(), 0);
    // Autarky leaves its variables in the CNF, with a unit. F does not imply it, so it is only a definition
    vector<Lit> fixed(cnf.nVars(), CMSat::lit_Undef);
    r.classes.resize(cnf.nVars());
    for (auto& [nv, c] : classes) {
        const auto of = std::find_if(c.begin(), c.end(), [&](const Lit l) {
            const auto& d = cnf.get_def(l.var());
            return d != nullptr && d->type == AIGT::t_const && !proj.count(l.var()); });
        if (of != c.end()) {
            const Lit first = *of;
            fixed[nv] = Lit(nv, first.sign() != cnf.get_def(first.var()).neg);
            for (const auto& l : c) {
                if (proj.count(l.var())) { err = "projection variable " + std::to_string(l.var() + 1) + " was set by autarky"; return; }
                if (l == first) defs[l.var()].aig = &cnf.get_def(l.var());
                else defs[l.var()].lit = (l.sign() != first.sign()) ? -(int)first.var() - 1 : (int)first.var() + 1;
            }
            continue;
        }
        std::sort(c.begin(), c.end(), [&](const Lit a, const Lit b) {
            const bool pa = proj.count(a.var()), pb = proj.count(b.var());
            return pa != pb ? pa : a < b; });
        rep[nv] = to_int(c[0]);
        r.classes[nv].push_back(rep[nv]);
        for (size_t i = 1; i < c.size(); i++) {
            const int l = to_int(c[i]);
            if (proj.count(c[i].var())) {
                r.cls.push_back({-rep[nv], l});
                r.cls.push_back({rep[nv], -l});
                r.classes[nv].push_back(l);
            } else defs[c[i].var()].lit = l > 0 ? rep[nv] : -rep[nv];
        }
    }
    vector<int> value(num_vars, 0);
    for (const auto& c : r.classes) for (const auto& l : c) value[std::abs(l) - 1] = l > 0 ? c[0] : -c[0];
    for (const auto& [v, def] : defs) {
        int l = def.lit;
        if (def.aig) {
            Lit x(v, false);
            const aig_lit* d = def.aig;
            for (uint32_t i = 0; i < num_vars && *d != nullptr && (*d)->type == AIGT::t_lit; i++, d = &cnf.get_def(x.var())) x = Lit((*d)->var, x.sign() != d->neg);
            if (const auto it = defs.find(x.var()); it != defs.end() && it->second.lit) l = x.sign() ? -it->second.lit : it->second.lit;
            else if (x.var() != v) l = x.sign() ? -value[x.var()] : value[x.var()];
        }
        if (l) maybe_equal.emplace_back((int)v + 1, l);
    }
    for (const auto& cl : cnf.get_clauses()) {
        if (std::any_of(cl.begin(), cl.end(), [&](const Lit l) { return fixed[l.var()] == l; })) { r.places.push_back(Arjun::Certified::gone); continue; }
        vector<int> c;
        for (const auto& l : cl) {
            if (fixed[l.var()] != CMSat::lit_Undef) continue;
            release_assert(rep[l.var()] != 0);
            c.push_back(l.sign() ? -rep[l.var()] : rep[l.var()]);
        }
        r.places.push_back(r.cls.size());
        r.cls.push_back(std::move(c));
    }
}

int Output::node_lit(const aig_lit& a) {
    int l;
    if (a->type == AIGT::t_const) l = true_lit;
    else if (a->type == AIGT::t_lit) l = (int)a->var + 1;
    else l = node_of.at(a->nid);
    return a.neg ? -l : l;
}

void Output::write_def(const uint32_t v, ProofFormat& out) {
    const auto& def = defs.at(v);
    int l = def.lit;
    if (def.aig) {
        vector<const aig_lit*> todo{def.aig};
        while (!todo.empty()) {
            const aig_lit& a = *todo.back();
            if (a->type != AIGT::t_and || node_of.count(a->nid)) { todo.pop_back(); continue; }
            const size_t before = todo.size();
            for (const auto* c : {&a->l, &a->r})
                if ((*c)->type == AIGT::t_and && !node_of.count((*c)->nid)) todo.push_back(c);
            if (todo.size() > before) continue;
            const int x = node_lit(a->l), y = node_lit(a->r), n = ++num_vars;
            node_of[a->nid] = n;
            r.def_nodes.emplace_back(x, y);
            out.define_and(n, {x, y});
            def_cls.push_back({-n, x});
            def_cls.push_back({-n, y});
            def_cls.push_back({n, -x, -y});
            todo.pop_back();
        }
        l = node_lit(*def.aig);
    }
    const int y = (int)v + 1;
    r.defs.emplace_back(y, l);
    out.define(y, l);
    def_cls.push_back({-y, l});
    def_cls.push_back({y, -l});
}

vector<vector<int>> Output::write_defs(ProofFormat& out) {
    // a definition can use other defined variables: those come first
    std::map<uint32_t, std::set<uint32_t>> uses;
    for (const auto& [v, d] : defs) {
        if (d.aig) AIG::get_dependent_vars(*d.aig, uses[v], v);
        else uses[v] = {(uint32_t)std::abs(d.lit) - 1};
    }
    if (!defs.empty()) {
        true_lit = ++num_vars;
        out.define_and(true_lit, {});
        def_cls.push_back({true_lit});
    }
    std::map<uint32_t, int> state;
    vector<uint32_t> todo;
    for (const auto& [first, _] : defs) {
        todo.push_back(first);
        while (!todo.empty()) {
            const uint32_t v = todo.back();
            if (state[v] == 2) { todo.pop_back(); continue; }
            if (state[v] == 1) { write_def(v, out); state[v] = 2; todo.pop_back(); continue; }
            state[v] = 1;
            for (const auto& u : uses.at(v)) if (defs.count(u) && state[u] != 2) {
                release_assert(state[u] == 0 && "definitions are cyclic");
                todo.push_back(u);
            }
        }
    }
    return std::move(def_cls);
}

}

// What the log of CMS says about the clauses it removed, from the end: they follow from those that are there later. Those
// without a reason: from the definitions, or it is a pass that does not log. Leaves out what it cannot prove quickly
static void replay_log(ImpliedProver& p, const CertifyLogs::Log& log_file, const Config& conf) {
    const double start = cpuTime();
    const CmsLog log(log_file);
    if (!log.ok()) { verb_print(1, "[certify] WARNING: the log " << log_file.fname << " is not usable"); return; }
    vector<uint64_t> id_of(log.num_ids(), 0);
    vector<vector<int>> cls;
    vector<ImpliedProver::Hint> hints;
    vector<int> cl;
    CmsLog::Deletion del;
    constexpr size_t long_reason = 50;
    vector<uint32_t> left;
    uint64_t no_reason = 0, bad_reason = 0, lemmas = 0;
    vector<char> tried(log.num_ids(), 0);
    // Arjun can drop clauses after CMS: those are not in the output, but follow from the definitions
    auto get_id = [&](const uint32_t id, const vector<int>& c) {
        if (id_of.at(id)) return id_of[id];
        id_of[id] = p.find(c);
        if (id_of[id] || tried[id] || log.is_lemma(id)) return id_of[id];
        tried[id] = 1;
        bool unknown;
        return id_of[id] = p.prove(c, 0, unknown);
    };
    auto get_hints = [&](const vector<uint32_t>& ids) {
        if (cls.size() < ids.size()) cls.resize(ids.size());
        hints.clear();
        for (const auto& h : ids) {
            auto& hint = cls[hints.size()];
            log.get_clause(h, hint);
            if (const uint64_t id = get_id(h, hint)) hints.push_back({&hint, id});
        }
    };
    // by the clauses of ids: 0 if this does not work
    auto replay = [&](const vector<uint32_t>& ids, const vector<int>& c) { get_hints(ids); return p.replay(c, hints); };
    // The lemmas that ids need, and those that they need. Each is only tried once: what they come from is already there
    vector<uint32_t> todo, lemma_ids;
    vector<int> lemma;
    auto add_lemmas = [&](const vector<uint32_t>& ids) {
        auto push = [&](const vector<uint32_t>& hs) { for (const auto& h : hs) if (log.is_lemma(h) && !tried[h]) todo.push_back(h); };
        push(ids);
        while (!todo.empty()) {
            const uint32_t id = todo.back();
            if (tried[id]) { todo.pop_back(); continue; }
            const size_t before = todo.size();
            log.get_reason(id, lemma_ids);
            push(lemma_ids);
            if (todo.size() > before) continue;
            todo.pop_back();
            tried[id] = 1;
            log.get_clause(id, lemma);
            id_of[id] = replay(lemma_ids, lemma);
            lemmas++;
        }
    };
    auto search = [&](const uint32_t id, const int max_confl, const bool use_defs = true) {
        bool unknown;
        id_of[id] = p.prove(cl, max_confl, unknown, use_defs);
        return id_of[id] != 0;
    };
    for (size_t i = log.num_deletions(); i-- > 0;) {
        log.get_deletion(i, del);
        if (del.kind == 'r') continue;
        log.get_clause(del.id, cl);
        if (std::any_of(cl.begin(), cl.end(), [&](int l) { return std::find(cl.begin(), cl.end(), -l) != cl.end(); })) continue;
        if (del.kind == 'w') {
            get_hints(del.implied_by);
            if ((id_of[del.id] = p.prove_eliminated(cl, hints))) continue;
            no_reason++;
        } else if (!del.implied_by.empty()) {
            // CMS had other clauses when it removed this one: from the output there is often a far shorter way
            if (del.implied_by.size() > long_reason && search(del.id, 0)) continue;
            add_lemmas(del.implied_by);
            if ((id_of[del.id] = replay(del.implied_by, cl))) continue;
            bad_reason++;
        } else no_reason++;
        if (!search(del.id, 0) && !(del.kind == 'd' && search(del.id, 1000, false)) && !search(del.id, 100)) left.push_back(del.id);
    }
    const size_t hard = left.size();
    std::erase_if(left, [&](const uint32_t id) { log.get_clause(id, cl); return search(id, 0) || search(id, 1000); });
    const auto& s = p.get_stats();
    verb_print(1, "[certify] log " << log_file.fname << " removed: " << log.num_deletions() << " no reason: " << no_reason
        << " not by its reason: " << bad_reason << " lemmas: " << lemmas << " hard: " << hard << " left: " << left.size() << " -- there: " << s.given << " from the log: " << s.replayed
        << " eliminated: " << s.eliminated << " by propagation: " << s.propagated << " by search: " << s.solved << " T: " << std::setprecision(2) << std::fixed << cpuTime() - start);
}

[[maybe_unused]] static string to_str(const vector<int>& cl) {
    string s;
    for (const auto& l : cl) s += " " + std::to_string(l);
    return s;
}

// Goals that no log has, with the clauses of the last log that are nearest: often it is there with other variables
[[maybe_unused]] static void trace_not_there(const ImpliedProver::ClauseMap<uint32_t>& want, const CmsLog& log, const vector<int>& rep) {
    constexpr int max_goals = 10, max_near = 5;
    vector<int> cl;
    int num = 0;
    for (const auto& [goal, _] : want) {
        if (num++ == max_goals) break;
        std::cout << "c o [certify-dbg] not in the logs:" << to_str(goal) << std::endl;
        int near = 0;
        for (uint32_t id = 0; id < log.num_ids() && near < max_near; id++) if (log.has(id)) {
            log.get_clause(id, cl);
            const size_t same = std::count_if(goal.begin(), goal.end(), [&](const int l) {
                return std::any_of(cl.begin(), cl.end(), [&](const int k) { return std::abs(k) == std::abs(l) || std::abs(rep[std::abs(k)]) == std::abs(l); }); });
            if (cl.size() > goal.size() || same == 0 || same + 1 < goal.size()) continue;
            near++;
            std::cout << "c o [certify-dbg]   near, ID " << id << " kind " << (int)log.kind(id) << ":" << to_str(cl) << std::endl;
        }
    }
}

// Derives goals as CMS did, from the input clauses: only what they need. rep: of the variables that are equal, the one in the
// output. CMS can have another one in its clauses
static void derive_from_logs(ImpliedProver& p, const vector<CertifyLogs::Log>& log_files, const vector<vector<int>>& goals,
        const vector<int>& rep, const Config& conf) {
    const double start = cpuTime();
    ImpliedProver::ClauseMap<uint32_t> want; // the last ID that has it
    auto add_goal = [&](vector<int> c) { if (ImpliedProver::normalize(c)) want.emplace(std::move(c), 0); };
    for (const auto& c : goals) add_goal(c);

    vector<std::unique_ptr<CmsLog>> logs(log_files.size());
    vector<vector<uint32_t>> need(log_files.size()); // from the last
    vector<int> cl;
    vector<uint32_t> ids;
    for (size_t k = logs.size(); k-- > 0 && !want.empty();) {
        logs[k] = std::make_unique<CmsLog>(log_files[k]);
        const auto& log = *logs[k];
        if (!log.ok()) continue;
        vector<char> needed(log.num_ids(), 0);
        for (uint32_t id = 0; id < log.num_ids(); id++) if (log.has(id) && !log.is_lemma(id)) {
            log.get_clause(id, cl);
            for (int i = 0; i < 2; i++) {
                if (ImpliedProver::normalize(cl)) if (const auto it = want.find(cl); it != want.end()) it->second = id;
                for (auto& l : cl) l = l > 0 ? rep[l] : -rep[-l];
            }
        }
        std::erase_if(want, [&](const auto& w) { if (w.second) needed[w.second] = 1; return w.second != 0; });
        for (uint32_t id = log.num_ids(); id-- > 0;) if (needed[id]) {
            log.get_clause(id, cl);
            if (p.find(cl)) continue;
            need[k].push_back(id);
            if (log.kind(id) == CmsLog::input) { add_goal(cl); continue; }
            log.get_reason(id, ids);
            for (const auto& h : ids) if (h < id && log.has(h)) needed[h] = 1;
        }
    }

    VERBOSE_DEBUG_DO(if (!logs.empty() && logs.back()) trace_not_there(want, *logs.back(), rep));

    uint64_t num = 0, no_reason = 0, bad_reason = 0, searched = 0, left = 0;
    vector<vector<int>> cls;
    vector<ImpliedProver::Hint> hints;
    for (size_t k = 0; k < logs.size(); k++) for (auto it = need[k].rbegin(); it != need[k].rend(); ++it) {
        const auto& log = *logs[k];
        num++;
        log.get_clause(*it, cl);
        log.get_reason(*it, ids);
        if (cls.size() < ids.size()) cls.resize(ids.size());
        hints.clear();
        for (const auto& h : ids) if (log.has(h)) {
            auto& hint = cls[hints.size()];
            log.get_clause(h, hint);
            if (const uint64_t id = p.find(hint)) hints.push_back({&hint, id});
        }
        if (!hints.empty() && p.replay(cl, hints)) continue;
        if (log.kind(*it) != CmsLog::input) {
            (ids.empty() ? no_reason : bad_reason)++;
            VERBOSE_DEBUG_DO(std::cout << "c o [certify-dbg] not by its reason, ID " << *it << ":" << to_str(cl) << std::endl;
                for (const auto& h : hints) std::cout << "c o [certify-dbg]   hint " << h.id << ":" << to_str(*h.cl) << std::endl);
        }
        if (!ImpliedProver::normalize(cl)) continue;
        bool unknown;
        if (p.prove(cl, 0, unknown)) continue;
        searched++;
        if (!p.prove(cl, 1000, unknown)) left++;
    }
    verb_print(1, "[certify] from the logs: " << num << " for " << goals.size() << " clauses, not there: " << want.size()
        << " no reason: " << no_reason << " not by its reason: " << bad_reason << " searched: " << searched << " left: " << left
        << " T: " << std::setprecision(2) << std::fixed << cpuTime() - start);
}

bool ArjunInt::write_certificate(const SimplifiedCNF& cnf, const vector<vector<Lit>>& input, const bool unsat,
        const string& fname, const Config& conf, string& err, Arjun::Certified* certified, const IndepChange* change,
        Arjun::UniCert* unicert) {
    struct RemoveLogs {
        ~RemoveLogs() {
            if (logs) for (auto* list : {&logs->logs, &logs->minimize}) {
                for (const auto& l : *list) remove(l.fname.c_str());
                list->clear();
            }
        }
        std::shared_ptr<CertifyLogs> logs;
    } remove_logs{conf.certify_logs};
    const double start = cpuTime();
    // For a circuit they do not matter: it has all models
    // With weights: only for a search over the output in the library "warjun", which has the weights of the input. The output keeps its
    // variables and projection, so the weights stay where they are; Arjun's own factor and weights are for the counter only
    const bool weighted = cnf.get_weighted() || !cnf.get_multiplier_weight()->is_one();
    const bool weights_ok = unicert && unicert->weighted && unicert->for_search && !change;
    if ((!certified || unicert) && weighted && !weights_ok) { err = "weights are not supported"; return false; }
    if (unicert && unicert->weighted && !weights_ok) { err = "a weighted certificate is only for a search after standalone_certify()"; return false; }
    Output output(cnf, unsat);
    if (!output.ok()) { err = output.err; return false; }
    StepLog steps(fname + ".steps");

    vector<vector<int>> in;
    for (const auto& cl : input) {
        in.emplace_back();
        for (const auto& l : cl) in.back().push_back(to_int(l));
    }
    const int nv = (int)cnf.get_orig_num_vars();
    auto to_set = [](const auto& vars) { std::set<int> s; for (const auto& v : vars) s.insert((int)v + 1); return s; };
    std::unique_ptr<ProofFormat> format;
    if (unicert) format = std::make_unique<UniCertFormat>(*unicert, nv, in, change ? to_set(change->sampl) : to_set(cnf.get_orig_sampl_vars()));
    else format = std::make_unique<TextFormat>(fname);
    auto& out = *format;

    // the short ones first, they help with the others
    auto prove_all = [&](ImpliedProver& p, const vector<vector<int>>& cls, const char* what, vector<uint32_t> order = {},
            std::function<void(const vector<uint32_t>&)> help = {}) {
        if (order.empty()) {
            for (uint32_t i = 0; i < cls.size(); i++) order.push_back(i);
            std::stable_sort(order.begin(), order.end(), [&](uint32_t a, uint32_t b) { return cls[a].size() < cls[b].size(); });
        }
        vector<uint64_t> ids(cls.size(), 0);
        std::erase_if(order, [&](const uint32_t i) {
            const auto& cl = cls[i];
            return std::any_of(cl.begin(), cl.end(), [&](int l) { return std::find(cl.begin(), cl.end(), -l) != cl.end(); });
        });
        // Those that are hard now can be easy once others are there
        for (int max_confl = 0; !order.empty();) {
            const size_t before = order.size();
            vector<uint32_t> left;
            for (const auto& i : order) {
                bool unknown;
                ids[i] = p.prove(cls[i], max_confl, unknown);
                if (unknown) left.push_back(i);
                else if (!ids[i]) {
                    err = string(what) + " does not follow:";
                    for (const auto& l : cls[i]) err += " " + std::to_string(l);
                    return vector<uint64_t>();
                }
            }
            order = std::move(left);
            verb_print(2, "[certify] " << what << " max confl: " << max_confl << " left: " << order.size() << "/" << before
                << " T: " << std::setprecision(2) << std::fixed << cpuTime() - start);
            if (help && !order.empty()) { std::exchange(help, {})(order); continue; }
            if (order.size() > before / 10 * 9) max_confl = max_confl == 0 ? 10 : max_confl < 0 || max_confl > 100000 ? -1 : max_confl * 10;
        }
        const auto& s = p.get_stats();
        verb_print(1, "[certify] " << what << " there: " << s.given << " by propagation: " << s.propagated
            << " (near: " << s.near << " cases: " << s.split << ") from the log: " << s.replayed << " by search: " << s.solved << " T: " << std::setprecision(2) << std::fixed << cpuTime() - start);
        return ids;
    };
    // the end of a part: its steps, and the IDs of what it had to show
    auto shown = [&](vector<uint64_t> ids) {
        if (!steps.finish(out, ids)) { err = "cannot write " + fname + ".steps"; return false; }
        out.shown(ids);
        return true;
    };

    // The projection becomes `to`, a subset of `from` or a superset: two copies of the CNF that share the smaller one agree
    // on the larger one. first: of the others, those to prove first, in this order. known: units and equivalences, from the
    // logs of the minimization
    auto change_proj = [&](const vector<vector<int>>& f_cls, const std::set<int>& from, const std::set<int>& to, const vector<int>& first,
            const char* what, const vector<vector<int>>& known = {}) {
        if (from == to) return true;
        const bool shrink = std::includes(from.begin(), from.end(), to.begin(), to.end());
        const auto& small = shrink ? to : from;
        const auto& big = shrink ? from : to;
        release_assert(std::includes(big.begin(), big.end(), small.begin(), small.end()));
        out.change_projection(small, big, to);
        auto second = [&](const int l) { return small.count(std::abs(l)) ? l : l > 0 ? l + nv + 1 : l - (nv + 1); };
        ImpliedProver p(steps, 2 * nv + 1);
        for (const auto& cl : f_cls) p.add_given(cl);
        for (auto cl : f_cls) {
            for (auto& l : cl) l = second(l);
            p.add_given(std::move(cl));
        }
        if (!known.empty() && conf.certify_logs && !conf.certify_logs->minimize.empty()) {
            vector<int> rep(2 * nv + 2);
            std::iota(rep.begin(), rep.end(), 0);
            auto logs = conf.certify_logs->minimize;
            auto goals = known;
            derive_from_logs(p, logs, goals, rep, conf);
            for (auto& log : logs) for (auto& l : log.orig) l = second(l);
            for (auto& cl : goals) for (auto& l : cl) l = second(l);
            derive_from_logs(p, logs, goals, rep, conf);
        }
        vector<vector<int>> equal;
        std::map<int, uint32_t> place;
        for (const auto& v : big) if (!small.count(v)) {
            place[v] = equal.size();
            equal.push_back({-v, nv + 1 + v});
            equal.push_back({v, -(nv + 1 + v)});
        }
        vector<uint32_t> order;
        auto add = [&](const uint32_t at) { order.push_back(at); order.push_back(at + 1); };
        for (const auto& v : first) if (const auto it = place.find(v); it != place.end()) { add(it->second); place.erase(it); }
        for (const auto& [_, at] : place) add(at);
        const auto ids = prove_all(p, equal, what, order);
        if (!err.empty()) return false;
        return shown(ids);
    };

    if (change && !unsat) {
        const auto& m = change->minimized;
        const auto orig = to_set(change->sampl);
        const auto indep = to_set(cnf.get_orig_sampl_vars());

        // The free variables flip together with those that are equivalent to them
        std::map<uint32_t, uint32_t> parent;
        auto root = [&](uint32_t v) { while (parent.count(v) && parent[v] != v) v = parent[v]; return v; };
        for (const auto& [a, b] : m.eq_lits) {
            const uint32_t x = root(a.var()), y = root(b.var());
            parent.emplace(a.var(), a.var()); parent.emplace(b.var(), b.var());
            if (x != y) parent[x] = y;
        }
        std::map<uint32_t, vector<int>> members;
        for (const auto& [v, _] : parent) members[root(v)].push_back((int)v + 1);
        vector<vector<int>> classes;
        std::set<uint32_t> done;
        auto with_free = indep;
        for (const auto& v : m.free_vars) {
            if (!done.insert(root(v)).second) { err = "two equivalent free variables"; return false; }
            auto& c = members[root(v)];
            if (c.empty()) c.push_back((int)v + 1);
            const auto x = std::find_if(c.begin(), c.end(), [&](int u) { return orig.count(u); });
            if (x != c.end()) std::swap(*x, c[0]);
            with_free.insert(c[0]);
            classes.push_back(c);
        }

        auto all = orig;
        all.insert(with_free.begin(), with_free.end());
        vector<int> first;
        for (auto it = m.dropped.rbegin(); it != m.dropped.rend(); ++it) first.push_back((int)*it + 1);
        if (!change_proj(in, orig, all, {}, "variable added to the projection")) return false;
        vector<vector<int>> known;
        auto dropped = [&](const Lit l) { const int v = (int)l.var() + 1; return all.count(v) && !with_free.count(v); };
        for (const auto& l : m.backbone) if (dropped(l)) known.push_back({to_int(l)});
        for (const auto& [a, b] : m.eq_lits) if (dropped(a) || dropped(b)) {
            known.push_back({to_int(a), -to_int(b)});
            known.push_back({-to_int(a), to_int(b)});
        }
        if (!change_proj(in, all, with_free, first, "variable dropped from the projection", known)) return false;

        if (!classes.empty()) {
            vector<uint32_t> cls_of(nv + 1, 0);
            for (uint32_t i = 0; i < classes.size(); i++) {
                for (const auto& v : classes[i]) cls_of[v] = i + 1;
            }
            out.flip(classes);
            ImpliedProver p(steps, nv);
            for (const auto& cl : in) p.add_given(cl);
            vector<vector<int>> flipped;
            for (const auto& cl : in) {
                vector<uint32_t> here;
                for (const auto& l : cl) {
                    const uint32_t c = cls_of[std::abs(l)];
                    if (c && std::find(here.begin(), here.end(), c) == here.end()) here.push_back(c);
                }
                // the checker has the last one first
                for (auto it = here.rbegin(); it != here.rend(); ++it) {
                    flipped.push_back(cl);
                    for (auto& l : flipped.back()) if (cls_of[std::abs(l)] == *it) l = -l;
                }
            }
            const auto ids = prove_all(p, flipped, "clause with a free variable flipped");
            if (!err.empty()) return false;
            if (!shown(ids)) return false;
        }
    }

    {
        out.output();
        ImpliedProver p(steps, cnf.get_orig_num_vars());
        for (const auto& cl : in) p.add_given(cl);
        auto help = [&](const vector<uint32_t>& hard) {
            if (!conf.certify_logs || conf.certify_logs->logs.empty()) return;
            vector<int> rep(nv + 1);
            std::iota(rep.begin(), rep.end(), 0);
            for (const auto& c : output.r.classes) for (const auto& l : c) rep[std::abs(l)] = l > 0 ? c[0] : -c[0];
            vector<vector<int>> goals;
            for (const auto& [v, l] : output.maybe_equal) {
                rep[v] = l;
                goals.push_back({-v, l});
                goals.push_back({v, -l});
            }
            for (const auto& i : hard) goals.push_back(output.r.cls[i]);
            // Puura's input also has what the minimization found
            auto logs = conf.certify_logs->minimize;
            logs.insert(logs.end(), conf.certify_logs->logs.begin(), conf.certify_logs->logs.end());
            derive_from_logs(p, logs, goals, rep, conf);
        };
        const auto ids = prove_all(p, output.r.cls, "clause of the output", {}, help);
        if (!err.empty()) return false;
        if (!shown(ids)) return false;
    }
    const auto def_cls = output.write_defs(out);
    if (certified) *certified = output.r;
    {
        out.input();
        ImpliedProver p(steps, output.num_vars);
        for (const auto& cl : output.r.cls) p.add_given(cl);
        for (const auto& cl : def_cls) p.add_given(cl, std::abs(cl[0]));
        const int first_node = nv + 2;
        for (size_t i = 0; i < output.r.def_nodes.size(); i++) p.add_gate(first_node + (int)i, output.r.def_nodes[i].first, output.r.def_nodes[i].second);
        for (const auto& [v, l] : output.r.defs) p.add_def(v, l);
        if (conf.certify_logs && !unsat) for (auto l = conf.certify_logs->logs.rbegin(); l != conf.certify_logs->logs.rend(); ++l)
            replay_log(p, *l, conf);
        const auto ids = prove_all(p, in, "clause of the input");
        if (!err.empty()) return false;
        if (!shown(ids)) return false;
    }
    if (!unsat) {
        const auto indep = to_set(cnf.get_orig_sampl_vars());
        auto ext = indep;
        for (const auto& v : cnf.get_opt_sampl_vars())
            if (!output.r.classes.at(v).empty()) ext.insert(std::abs(output.r.classes[v][0]));
        if (!change_proj(output.r.cls, indep, ext, {}, "variable of the extension")) return false;
    }
    if (!out.finish()) { err = "cannot write " + fname; return false; }
    return true;
}
