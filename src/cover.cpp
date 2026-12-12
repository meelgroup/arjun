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

// Model covering: decides ∀X ∃Y φ(X,Y), φ a CNF, by CEGAR over two solvers.
// y_solver holds φ and, for an X given as assumptions, finds a Y or proves
// there is none. x_solver is over X only and proposes the next X that no Y
// found so far covers. Split each clause into its X part U and its Y part E:
// a Y from y_solver works for exactly the X that satisfy U of every clause
// whose E it leaves false, so x_solver gets "one of those U is false". A
// helper var per distinct U (true: all of U is false) keeps these refinements
// short. The fewer U a Y
// needs, the more X it covers: RefinementMinimizer looks for such Y.
// x_solver UNSAT: every X has a Y, and the models, first one that works wins,
// are the Skolem functions. y_solver UNSAT for an X: the cube of its failed
// assumptions has no Y.
//
// This is the abstraction refinement of AReQS [1], generalised to any number
// of quantifier levels by RAReQS [2], with the clauses' universal parts
// selected by variables as in QESTO [3] and CAQE [4]. An earlier comparison
// of 2QBF algorithms, CEGAR among them, is [5].
//
// For counting (CoverDrop), X are the sampling vars and the
// clauses of X only are assumed, not checked. A component whose X all have
// a Y is removed. With NoY::keep, the X-cubes with no Y are kept, minimized,
// as clauses: when x_solver is UNSAT they are ∃Y of the component, which replaces
// it. That is quantifier elimination by minimal blocking clauses, as in [6].
//
// [1] M. Janota, J. Marques-Silva: Abstraction-Based Algorithm for 2QBF. SAT 2011
// [2] M. Janota, W. Klieber, J. Marques-Silva, E. Clarke: Solving QBF with
//     Counterexample Guided Refinement. SAT 2012, and AIJ 234, 2016
// [3] M. Janota, J. Marques-Silva: Solving QBF by Clause Selection. IJCAI 2015
// [4] M. N. Rabe, L. Tentrup: CAQE: A Certifying QBF Solver. FMCAD 2015
// [5] D. P. Ranjan, D. Tang, S. Malik: A Comparative Study of 2QBF Algorithms. SAT 2004
// [6] J. Brauer, A. King, J. Kriener: Existential Quantification as Incremental SAT. CAV 2011

#include "cover.h"
#include <iomanip>
#include <iostream>
#include <algorithm>
#include <cmath>
#include <functional>
#include <numeric>
#include <unordered_set>

using namespace ArjunNS;
using namespace ArjunInt;
using namespace CMSat;
using std::vector;
using std::map;
using std::set;
using NoY = CoverComponent::Conf::NoY;

// Per var of cls: X, a function of X only, or a y; and which ones have a def or no clause
CoverComponent::Classified CoverComponent::classify_defined(const CoverProblem& problem, const vector<vector<Lit>>& cls) {
    SLOW_DEBUG_DO(for (const auto& cl : cls) for (const auto& l : cl) assert(l.var() < problem.size()));
    Classified ret;
    auto& state = ret.kind;
    auto& defined = ret.defined;
    auto& unconstrained = ret.unconstrained;
    vector<char> in_cls(problem.size(), 0);
    state.assign(problem.size(), VarKind::unseen);
    for (const auto& cl : cls) for (const auto& l : cl) in_cls[l.var()] = 1;
    std::function<bool(uint32_t)> fun_of_x = [&](const uint32_t v) {
        if (problem.is_x[v]) return true;
        if (state[v] != VarKind::unseen) return state[v] == VarKind::fun_of_x;
        if (!problem.defined(v)) {
            state[v] = in_cls[v] ? VarKind::y : VarKind::fun_of_x;
            if (!in_cls[v]) unconstrained.push_back(v);
            return state[v] == VarKind::fun_of_x;
        }
        set<uint32_t> deps;
        AIG::get_dependent_vars(problem.def[v], deps, v);
        bool all_x = true;
        for (const auto& d : deps) all_x &= fun_of_x(d);
        state[v] = all_x ? VarKind::fun_of_x : VarKind::y;
        defined.push_back(v);
        return all_x;
    };
    for (const auto& cl : cls) for (const auto& l : cl) fun_of_x(l.var());
    return ret;
}

// The x side and the ys get their solver vars; y_solver gets the clauses
void CoverComponent::add_vars_and_cls() {
    assert(x_side.empty() && y_vars.empty() && solver_var.empty());
    assert(x_solver.nVars() == 0 && y_solver.nVars() == 0);
    auto classified = classify_defined(problem, comp_cls);
    state = std::move(classified.kind);
    defined = std::move(classified.defined);
    unconstrained = std::move(classified.unconstrained);
    // a component of a counted CNF: the universals of the rest are no matter
    vector<char> in_cls(num_vars, !cconf.assume_outer);
    for (const auto& cl : comp_cls) for (const auto& l : cl) in_cls[l.var()] = 1;
    for (uint32_t v = 0; v < num_vars; v++) if (problem.is_x[v] && in_cls[v]) x_side.push_back(v);
    num_x = x_side.size();
    for (const auto& v : defined) if (state[v] == VarKind::fun_of_x) x_side.push_back(v);
    on_x_side.assign(num_vars, 0);
    for (const auto& v : x_side) on_x_side[v] = 1;

    solver_var.assign(num_vars, none);
    for (const auto& v : x_side) {
        new_y_var(v);
        x_solver.new_var();
    }
    for (const auto& cl : comp_cls) {
        // only x_solver gets them: y_solver's cubes are then over the X of the y
        // clauses, and do not tie together X the rest of the CNF keeps apart
        if (cconf.assume_outer && std::all_of(cl.begin(), cl.end(), [&](const Lit l) { return on_x_side[l.var()]; }))
            continue;
        vector<Lit> cl_y;
        for (const auto& l : cl) {
            if (solver_var[l.var()] == none) {
                new_y_var(l.var());
                y_vars.push_back(l.var());
            }
            cl_y.push_back(in_solvers(l));
        }
        y_solver.add_clause(cl_y);
    }
    for (const auto& v : defined) if (solver_var[v] == none) new_y_var(v);
    for (const auto& v : unconstrained) {
        new_y_var(v);
        y_solver.add_clause({Lit(solver_var[v], true)});
    }
    // the x side has the same index in both solvers, X first
    assert(num_x <= x_side.size());
    for (uint32_t i = 0; i < x_side.size(); i++) assert(solver_var[x_side[i]] == i);
}

// the X of the assumptions with the ys of model satisfy what y_solver got of comp_cls
bool CoverComponent::model_satisfies(const vector<lbool>& model) const {
    assert(assumps.size() == num_x);
    assert(model.size() == y_solver.nVars());
    for (const auto& a : assumps)
        if (model[a.var()] != boolToLBool(!a.sign())) return false;
    for (const auto& cl : comp_cls) {
        if (cconf.assume_outer && std::all_of(cl.begin(), cl.end(), [&](const Lit l) { return on_x_side[l.var()]; }))
            continue;
        if (std::none_of(cl.begin(), cl.end(), [&](const Lit l) { return model[solver_var[l.var()]] == boolToLBool(!l.sign()); }))
            return false;
    }
    return true;
}

// y_solver keeps to the functions, so that its models are ones x_solver can rule out
void CoverComponent::tie_defs() {
    assert(solver_var.size() == num_vars);
    assert(aig_refs.empty());
    for (uint32_t v = 0; v < num_vars; v++) if (solver_var[v] != none) defs_in_y.leaf[v] = AIG::new_lit(solver_var[v]);
    for (const auto& v : x_side) {
        defs_in_x.leaf[v] = AIG::new_lit(solver_var[v]);
        defs_in_vars.leaf[v] = AIG::new_lit(v);
    }
    for (const auto& v : unconstrained) defs_in_x.leaf[v] = defs_in_vars.leaf[v] = aig_mng.new_const(false);
    auto tie_to_def = [&](MetaSolver& s, AIGToCNF<MetaSolver>& enc, const uint32_t v) {
        aig_refs.push_back(defs_in_y.of_aig(problem.def[v]).a);
        const Lit out = enc.encode(aig_refs.back());
        const Lit me = Lit(solver_var[v], false);
        s.add_clause({~out, me});
        s.add_clause({out, ~me});
    };
    for (const auto& v : defined) tie_to_def(y_solver, enc_y, v);
    for (uint32_t i = num_x; i < x_side.size(); i++) tie_to_def(x_solver, enc_x, x_side[i]);
}

// A helper per distinct x part of the clauses with ys, in x_solver, and the clauses split by it
void CoverComponent::add_helpers() {
    assert(helpers.empty() && split_cls.empty() && y_def_cls.empty() && x_cls_solver.empty());
    assert(x_solver.nVars() >= x_side.size());
    helper_base = x_solver.nVars();
    map<vector<Lit>, uint32_t> helper_of;
    for (const auto& cl : comp_cls) {
        if (std::any_of(cl.begin(), cl.end(), [&](const Lit l) { return problem.defined(l.var()) && !on_x_side[l.var()]; })) {
            y_def_cls.push_back(cl);
            continue;
        }
        vector<Lit> x_part, y_part;
        for (const auto& l : cl) {
            if (on_x_side[l.var()]) x_part.push_back(l);
            else y_part.push_back(in_solvers(l));
        }
        if (x_part.empty()) continue;
        if (y_part.empty()) {
            for (auto& l : x_part) l = in_solvers(l);
            x_cls_solver.push_back(x_part);
            continue;
        }
        std::sort(x_part.begin(), x_part.end());
        const auto [it, inserted] = helper_of.try_emplace(x_part, helpers.size());
        if (inserted) {
            x_solver.new_var();
            Helper h{x_part, Lit(x_solver.nVars()-1, false), aig_mng.new_const(false)};
            for (const auto& l : x_part) {
                x_solver.add_clause({~h.lit, ~in_solvers(l)});
                h.x_part_true = AIG::new_or(h.x_part_true, AIG::new_lit(l));
            }
            helpers.push_back(std::move(h));
        }
        split_cls.push_back({y_part, it->second});
    }
}

// A selector per helper in y_solver: true, the y parts of its clauses hold
RefinementMinimizer::RefinementMinimizer(MetaSolver& _y_solver, const vector<SplitClause>& split_cls,
        const uint32_t num_helpers, const Arjun::CoverConf& cconf) :
        y_solver(&_y_solver), sel_base(_y_solver.nVars()), max_calls(cconf.max_minim_calls),
        max_wait(cconf.max_minim_wait), backoff(num_helpers, 0), skip_rounds(num_helpers, 0),
        is_false_helper(num_helpers, 0), in_core(num_helpers, 0) {
    for (const auto& split : split_cls) assert(split.helper < num_helpers);
    for (uint32_t i = 0; i < num_helpers; i++) y_solver->new_var();
    for (const auto& split : split_cls) {
        auto cl = split.y_part;
        cl.push_back(~selector(split.helper));
        y_solver->add_clause(cl);
    }
}

// a model that satisfies many existential parts makes a short refinement
void CoverComponent::set_phases() {
    for (const auto& v : y_vars) assert(solver_var[v] != none);
    vector<int> pos_occ(y_solver.nVars(), 0);
    for (const auto& split : split_cls) for (const auto& l : split.y_part) pos_occ[l.var()] += l.sign() ? -1 : 1;
    for (const auto& v : y_vars) if (!problem.defined(v)) y_solver.set_phase(Lit(solver_var[v], pos_occ[solver_var[v]] <= 0));
}

// Asks y_solver for a model of the same X that leaves fewer helpers' y parts false
vector<lbool> RefinementMinimizer::minimize(vector<lbool> model, vector<Lit>& assumps,
        const vector<uint32_t>& false_helpers, const std::function<lbool(vector<Lit>&)>& solve,
        const std::function<bool()>& out_of_ticks) {
    assert(!false_helpers.empty());
    for (const auto& i : false_helpers) assert(i < is_false_helper.size());
    for (const auto& a : assumps) assert(a.var() < sel_base);
    assert(model.size() >= sel_base + is_false_helper.size());
    SLOW_DEBUG_DO(for (const auto& f : in_core) assert(!f));
    const size_t num_x = assumps.size();
    std::fill(is_false_helper.begin(), is_false_helper.end(), 0);
    for (const auto& i : false_helpers) is_false_helper[i] = 1;
    for (uint32_t i = 0; i < is_false_helper.size(); i++)
      if (!is_false_helper[i]) assumps.push_back(selector(i));
    const size_t base = assumps.size();
    vector<uint32_t> to_try, still_to_try;
    for (const auto& i : false_helpers) {
        if (skip_rounds[i]) skip_rounds[i]--;
        else to_try.push_back(i);
    }

    // Capped: with every core a single helper, it is a call per helper
    for (uint32_t n = 0; !to_try.empty() && n < max_calls && !out_of_ticks(); n++) {
        assumps.resize(base);
        for (const auto& i : to_try) assumps.push_back(selector(i));
        calls++;
        const auto ret = solve(assumps);
        if (ret == l_Undef) break;
        if (ret == l_True) {
            model = y_solver->get_model();
            for (const auto& i : to_try) backoff[i] = 0;
            break;
        }
        const auto core = y_solver->get_conflict();
        for (const auto& l : core) if (l.var() >= sel_base) in_core[l.var() - sel_base] = 1;
        still_to_try.clear();
        for (const auto& i : to_try) {
            if (!in_core[i]) { still_to_try.push_back(i); continue; }
            backoff[i] = std::min(backoff[i] * 2 + 1, max_wait);
            skip_rounds[i] = backoff[i];
        }
        for (const auto& l : core) if (l.var() >= sel_base) in_core[l.var() - sel_base] = 0;
        assert(still_to_try.size() < to_try.size());
        std::swap(to_try, still_to_try);
    }
    assumps.resize(num_x);
    return model;
}

void CoverComponent::setup_flip() {
    can_flip.assign(y_solver.nVars(), 0);
    for (const auto& v : y_vars) if (!problem.defined(v)) can_flip[solver_var[v]] = 1;
    vector<char> seen(num_vars, 0);
    vector<const AIG*> todo;
    for (const auto& v : defined) todo.push_back(problem.def[v].get());
    std::unordered_set<const AIG*, Subst::NidHash> visited;
    while (!todo.empty()) {
        const AIG* n = todo.back();
        todo.pop_back();
        if (!visited.insert(n).second) continue;
        if (n->type == AIGT::t_lit) {
            const uint32_t v = n->var;
            if (seen[v]) continue;
            seen[v] = 1;
            if (solver_var[v] != none) can_flip[solver_var[v]] = 0;
            if (problem.defined(v)) todo.push_back(problem.def[v].get());
        } else if (n->type == AIGT::t_and) {
            todo.push_back(n->l.get());
            todo.push_back(n->r.get());
        }
    }
}

namespace {
// false: a tautology
bool normalize(vector<Lit>& cl) {
    std::sort(cl.begin(), cl.end());
    cl.erase(std::unique(cl.begin(), cl.end()), cl.end());
    for (size_t i = 1; i < cl.size(); i++) if (cl[i].var() == cl[i-1].var()) return false;
    return true;
}
}

void CoverComponent::setup_sls() {
    assert(sls_cls.empty() && sls_y_part.empty());
    const uint32_t nv = y_solver.nVars();
    sls_occ.assign(2*nv, {});
    for (const auto& orig : comp_cls) {
        if (cconf.assume_outer && std::all_of(orig.begin(), orig.end(), [&](const Lit l) { return on_x_side[l.var()]; }))
            continue;
        vector<Lit> cl;
        for (const auto& l : orig) cl.push_back(in_solvers(l));
        if (!normalize(cl)) continue;
        for (const auto& l : cl) sls_occ[l.toInt()].push_back(sls_cls.size());
        sls_cls.push_back(std::move(cl));
    }
    y_part_occ.assign(2*nv, {});
    helper_y_parts.assign(helpers.size(), {});
    for (const auto& split : split_cls) {
        auto yp = split.y_part;
        if (!normalize(yp)) continue;
        for (const auto& l : yp) y_part_occ[l.toInt()].push_back(sls_y_part.size());
        helper_y_parts[split.helper].push_back(sls_y_part.size());
        sls_y_helper.push_back(split.helper);
        sls_y_part.push_back(std::move(yp));
    }
    helper_delta.assign(helpers.size(), 0);
    false_pos.assign(helpers.size(), none);
    last_flip.assign(nv, 0);
}

// Flipping p true: false if a clause would be false. Otherwise the change
// in the helpers with a false y part, and in the false y parts
bool CoverComponent::sls_score(const vector<lbool>& model, const Lit p, int32_t& d_helpers, int32_t& d_split) {
    const Lit q = ~p;
    assert(model[p.var()] != boolToLBool(!p.sign()));
    const bool q_true = model[q.var()] == boolToLBool(!q.sign());
    d_split = 0;
    if (q_true) {
        sls_work += sls_occ[q.toInt()].size();
        for (const auto& c : sls_occ[q.toInt()]) if (cls_true[c] == 1) return false;
    }
    touched.clear();
    auto touch = [&](const uint32_t h, const int32_t d) {
        if (helper_delta[h] == 0) touched.push_back(h);
        helper_delta[h] += d;
    };
    if (q_true) for (const auto& s : y_part_occ[q.toInt()]) if (y_part_true[s] == 1) {
        d_split++;
        touch(sls_y_helper[s], 1);
    }
    for (const auto& s : y_part_occ[p.toInt()]) if (y_part_true[s] == 0) {
        d_split--;
        touch(sls_y_helper[s], -1);
    }
    sls_work += y_part_occ[q.toInt()].size() + y_part_occ[p.toInt()].size();
    d_helpers = 0;
    for (const auto& h : touched) {
        d_helpers += (helper_false[h] + helper_delta[h] > 0) - (helper_false[h] > 0);
        helper_delta[h] = 0;
    }
    return true;
}

void CoverComponent::sls_flip(vector<lbool>& model, const Lit p, const uint64_t step) {
    const Lit q = ~p;
    const bool q_true = model[q.var()] == boolToLBool(!q.sign());
    trail_var.push_back(p.var());
    trail_val.push_back(model[p.var()]);
    model[p.var()] = boolToLBool(!p.sign());
    last_flip[p.var()] = step;
    auto set_false = [&](const uint32_t h, const int32_t d) {
        const bool was = helper_false[h];
        helper_false[h] += d;
        if (was == (bool)helper_false[h]) return;
        if (helper_false[h]) {
            false_pos[h] = false_helpers.size();
            false_helpers.push_back(h);
        } else {
            const uint32_t last = false_helpers.back();
            false_helpers[false_pos[h]] = last;
            false_pos[last] = false_pos[h];
            false_helpers.pop_back();
            false_pos[h] = none;
        }
    };
    if (q_true) {
        for (const auto& c : sls_occ[q.toInt()]) cls_true[c]--;
        for (const auto& s : y_part_occ[q.toInt()]) if (--y_part_true[s] == 0) {
            false_y_parts++;
            set_false(sls_y_helper[s], 1);
        }
    }
    for (const auto& c : sls_occ[p.toInt()]) cls_true[c]++;
    for (const auto& s : y_part_occ[p.toInt()]) if (y_part_true[s]++ == 0) {
        false_y_parts--;
        set_false(sls_y_helper[s], -1);
    }
    sls_work += sls_occ[q.toInt()].size() + sls_occ[p.toInt()].size();
}

// A walk from the model: at a helper with a false y part, the
// flip that fixes one of its y parts with the fewest helpers, then y parts,
// false, every clause staying true. A var flipped in the last few steps
// waits, unless it gives a new best. Ends at the best model it saw
void CoverComponent::sls(vector<lbool>& model) {
    constexpr uint64_t tabu = 10;
    auto is_true = [&](const Lit l) { return model[l.var()] == boolToLBool(!l.sign()); };
    cls_true.assign(sls_cls.size(), 0);
    for (uint32_t c = 0; c < sls_cls.size(); c++) {
        for (const auto& l : sls_cls[c]) cls_true[c] += is_true(l);
        sls_work += sls_cls[c].size();
        assert(cls_true[c] > 0);
    }
    y_part_true.assign(sls_y_part.size(), 0);
    helper_false.assign(helpers.size(), 0);
    false_helpers.clear();
    false_y_parts = 0;
    for (uint32_t h = 0; h < helpers.size(); h++) {
        false_pos[h] = none;
        for (const auto& s : helper_y_parts[h]) {
            for (const auto& l : sls_y_part[s]) y_part_true[s] += is_true(l);
            sls_work += sls_y_part[s].size();
            if (y_part_true[s] == 0) { helper_false[h]++; false_y_parts++; }
        }
        if (helper_false[h]) {
            false_pos[h] = false_helpers.size();
            false_helpers.push_back(h);
        }
    }
    std::fill(last_flip.begin(), last_flip.end(), 0);
    trail_var.clear();
    trail_val.clear();
    size_t best_len = 0;
    uint32_t best = false_helpers.size(), best_split = false_y_parts;
    uint64_t best_step = 0;
    for (uint64_t step = 1; step <= cconf.sls_flips && step - best_step <= cconf.sls_stall && !false_helpers.empty() && !out_of_ticks(); step++) {
        stats.sls_flips++;
        const uint32_t h = false_helpers[rng() % false_helpers.size()];
        Lit pick = lit_Undef;
        int32_t pick_h = 0, pick_s = 0;
        for (const auto& s : helper_y_parts[h]) {
            if (y_part_true[s]) continue;
            for (const auto& p : sls_y_part[s]) {
                if (!can_flip[p.var()]) continue;
                int32_t dh, ds;
                if (!sls_score(model, p, dh, ds)) continue;
                const bool improves = (int64_t)false_helpers.size() + dh < best ||
                    ((int64_t)false_helpers.size() + dh == best && (int64_t)false_y_parts + ds < best_split);
                if (last_flip[p.var()] && step - last_flip[p.var()] <= tabu && !improves) continue;
                if (pick == lit_Undef || dh < pick_h || (dh == pick_h && ds < pick_s)) {
                    pick = p;
                    pick_h = dh;
                    pick_s = ds;
                }
            }
        }
        if (pick == lit_Undef) continue;
        sls_flip(model, pick, step);
        if (false_helpers.size() < best || (false_helpers.size() == best && false_y_parts < best_split)) {
            best = false_helpers.size();
            best_split = false_y_parts;
            best_len = trail_var.size();
            best_step = step;
        }
    }
    while (trail_var.size() > best_len) {
        model[trail_var.back()] = trail_val.back();
        trail_var.pop_back();
        trail_val.pop_back();
    }
}

// The helpers of the clauses whose y part model leaves false
void CoverComponent::compute_refinement(const vector<lbool>& model) {
    assert(model.size() == y_solver.nVars());
    refinement.clear();
    for (const auto& split : split_cls) {
        const bool sat = std::any_of(split.y_part.begin(), split.y_part.end(),
                [&](const Lit l) { return model[l.var()] == boolToLBool(!l.sign()); });
        if (!sat) refinement.push_back(helpers[split.helper].lit);
    }
    std::sort(refinement.begin(), refinement.end());
    refinement.erase(std::unique(refinement.begin(), refinement.end()), refinement.end());
}

// the X that satisfy the y_def_cls, given the ys in s.val
aig_lit CoverComponent::y_def_cls_hold(Subst& s) {
    assert(!y_def_cls.empty());
    s.new_round();
    aig_lit ret = aig_mng.new_const(true);
    for (const auto& cl : y_def_cls) {
        aig_lit cl_true = aig_mng.new_const(false);
        for (const auto& l : cl) {
            const auto a = s.of_var(l.var()).a;
            cl_true = AIG::new_or(cl_true, l.sign() ? ~a : a);
        }
        ret = AIG::new_and(ret, cl_true);
    }
    return ret;
}

// y takes its value from the first model that works for X. Built from
// the rarer value of y, the other one is the default
void CoverComponent::build_funs(Funs& funs) {
    assert(cconf.need_funs);
    assert(ref_models.size() == refinements.size() * y_vars.size());
    assert(funs.empty());
    // `before`: an earlier model works. In blocks, a chain would be as deep as the rounds
    const uint32_t num_refs = refinements.size();
    const uint32_t block_size = cconf.fun_blocks ? std::max<uint32_t>(1, std::sqrt(num_refs)) : 1;
    vector<aig_lit> first_works;
    aig_lit before_block = aig_mng.new_const(false), in_block = aig_mng.new_const(false);
    for (uint32_t r = 0; r < num_refs; r++) {
        if (r % block_size == 0) {
            before_block = AIG::new_or(before_block, in_block);
            in_block = aig_mng.new_const(false);
        }
        for (uint32_t i = 0; i < y_vars.size(); i++) defs_in_vars.val[y_vars[i]] = boolToLBool(ref_models[r * y_vars.size() + i]);
        aig_lit model_works = y_def_cls.empty() ? aig_mng.new_const(true) : y_def_cls_hold(defs_in_vars);
        for (const auto& h : refinements[r]) model_works = AIG::new_and(model_works, helpers[helper_idx(h)].x_part_true);
        first_works.push_back(AIG::new_and(model_works, ~AIG::new_or(before_block, in_block)));
        in_block = AIG::new_or(in_block, model_works);
    }
    vector<aig_lit> when_val;
    for (uint32_t i = 0; i < y_vars.size(); i++) {
        if (problem.defined(y_vars[i])) continue;
        uint32_t num_ones = 0;
        for (uint32_t r = 0; r < num_refs; r++) num_ones += ref_models[r * y_vars.size() + i];
        const bool val = num_ones * 2 <= num_refs;
        when_val.clear();
        for (uint32_t r = 0; r < num_refs; r++) if (ref_models[r * y_vars.size() + i] == val) when_val.push_back(first_works[r]);
        for (uint32_t step = 1; step < when_val.size(); step *= 2)
            for (uint32_t j = 0; j + step < when_val.size(); j += 2 * step) when_val[j] = AIG::new_or(when_val[j], when_val[j + step]);
        const aig_lit fun = when_val.empty() ? aig_mng.new_const(false) : when_val[0];
        funs.emplace_back(y_vars[i], val ? fun : ~fun);
    }
}

// One [cover] line of the component's progress, with what it ended with
void CoverComponent::print_stats(const char* what) {
    if (!verb) return;
    const uint64_t refs = stats.rounds - stats.num_cubes;
    std::cout << "c o [cover] " << what << " rounds: " << stats.rounds << " no-Y cubes: " << stats.num_cubes
        << " outer defs: " << x_side.size() - num_x << " y-def cls: " << y_def_cls.size()
        << " outer cls: " << x_cls_solver.size()
        << " helpers: " << helpers.size() << std::fixed
        << " avg refinement: " << std::setprecision(1) << (refs ? (double)stats.ref_lits / refs : 0)
        << " avg cube: " << (stats.num_cubes ? (double)stats.cube_lits / stats.num_cubes : 0)
        << " sls flips: " << stats.sls_flips << " removed: " << stats.sls_removed
        << " minim calls: " << minimizer.calls << " removed: " << stats.minim_removed
        << " cost: " << std::setprecision(2) << budget_used << " of " << cconf.budget
        << " ticks(M) x: " << x_solver.get_sum_ticks() / 1e6 << " y: " << y_solver.get_sum_ticks() / 1e6
        << " y-def: " << defs_in_x.work * 10 / 1e6
        << " confl x: " << x_solver.get_sum_conflicts() << " y: " << y_solver.get_sum_conflicts()
        << " vars x: " << x_solver.nVars() << " y: " << y_solver.nVars()
        << " T: " << (cpuTime() - stats.start_time) << " (setup: " << stats.setup_time << " x: " << stats.x_time
        << " y: " << stats.y_time << " refine: " << stats.refine_time << " y-def: " << stats.y_def_time
        << " funs: " << stats.funs_time << ")" << std::endl;
}

// A call that would go over max_ticks stops and gives up the component
lbool CoverComponent::solve(MetaSolver& solver, vector<Lit>* assumptions) {
    if (assumptions) for (const auto& a : *assumptions) assert(a.var() < solver.nVars());
    if (max_ticks) {
        const uint64_t used = ticks();
        if (used >= max_ticks) gave_up = true;
        if (gave_up) return l_Undef;
        solver.set_max_ticks(max_ticks - used);
    }
    if (&solver == &x_solver) x_var_ticks += x_solver.nVars();
    const auto ret = assumptions ? solver.solve(assumptions) : solver.solve();
    if (ret == l_Undef) gave_up = true;
    return ret;
}

// Prints the outcome, returns it
lbool CoverComponent::finish(const lbool ret) {
    print_stats(ret == l_True ? "all X covered" : ret == l_False ? "X with no Y" : "gave up");
    return ret;
}

// The X of x_solver's model, in the numbering of problem
void CoverComponent::cex_from_x_solver(vector<lbool>& cex) {
    assert(cex.empty());
    cex.assign(num_vars, l_Undef);
    for (uint32_t i = 0; i < num_x; i++) cex[x_side[i]] = x_solver.get_model()[solver_var[x_side[i]]];
}

// A clause of x side vars only: an X that falsifies it has no Y. As a
// helper it would be in every refinement
bool CoverComponent::x_cls_cex(vector<lbool>& cex) {
    assert(cex.empty());
    assert(cconf.no_y == NoY::stop && !cconf.assume_outer);
    assert(stats.rounds == 0);
    if (x_cls_solver.empty()) return false;
    x_solver.new_var();
    vector<Lit> falsified = {Lit(x_solver.nVars()-1, true)};
    for (const auto& cl : x_cls_solver) {
        x_solver.new_var();
        falsified.emplace_back(x_solver.nVars()-1, false);
        for (const auto& l : cl) x_solver.add_clause({~falsified.back(), ~l});
    }
    x_solver.add_clause(falsified);
    assumps = {~falsified[0]};
    const auto ret = timed(stats.x_time, [&] { return solve(x_solver, &assumps); });
    if (ret == l_True) {
        cex_from_x_solver(cex);
        return true;
    }
    if (ret == l_Undef) return false;
    x_solver.add_clause({falsified[0]});
    return false;
}

// no X in the cube of y_solver's conflict has a Y, so any function will do there
void CoverComponent::block_no_y_cube() {
    // y_solver just found no Y for the X in assumps
    assert(cconf.no_y != NoY::stop);
    assert(assumps.size() == num_x);
    auto cube = y_solver.get_conflict();
    // A kept cube becomes a clause of the counted CNF: the shorter, the more it propagates
    if (cconf.no_y == NoY::keep && cconf.minim_cubes) {
        vector<Lit> cand = cube, without_l;
        for (const auto& l : cand) {
            if (out_of_ticks()) break;
            if (std::find(cube.begin(), cube.end(), l) == cube.end()) continue;
            without_l.clear();
            for (const auto& l2 : cube) if (l2 != l) without_l.push_back(~l2);
            if (timed(stats.y_time, [&] { return solve(y_solver, &without_l); }) == l_False) cube = y_solver.get_conflict();
        }
    }
    for (const auto& l : cube) assert(l.var() < num_x);
    SLOW_DEBUG_DO({
        vector<Lit> cube_negated;
        for (const auto& l : cube) cube_negated.push_back(~l);
        assert(y_solver.solve(&cube_negated) == l_False);
    });
    stats.cube_lits += cube.size();
    budget_used += frac_squared(cube.size(), num_x);
    x_solver.add_clause(cube);
    stats.num_cubes++;
    if (cconf.no_y == NoY::keep) {
        kept_cubes.emplace_back();
        for (const auto& l : cube) kept_cubes.back().emplace_back(x_side[l.var()], l.sign());
        return;
    }
    // From here on x_solver only picks an X that has a Y: cubes say
    // little, the files that have them need 100k+ of them
    if (stats.num_cubes == 1 && cconf.no_y_cls) x_solver_gets_cls();
}

// x_solver gets all of comp_cls, ys included, so it only proposes X that have a Y
void CoverComponent::x_solver_gets_cls() {
    assert(cconf.no_y == NoY::skip);
    assert(stats.num_cubes == 1);
    vector<uint32_t> to_x(num_vars, none);
    for (const auto& v : x_side) to_x[v] = solver_var[v];
    for (const auto& v : y_vars) {
        to_x[v] = x_solver.nVars();
        x_solver.new_var();
    }
    vector<Lit> cl2;
    for (const auto& cl : comp_cls) {
        cl2.clear();
        for (const auto& l : cl) cl2.emplace_back(to_x[l.var()], l.sign());
        x_solver.add_clause(cl2);
    }
}

// x_solver gets the X that the model of y_solver settles
void CoverComponent::refine() {
    const double refine_start = cpuTime();
    auto model = y_solver.get_model();
    assert(assumps.size() == num_x);
    SLOW_DEBUG_DO(assert(model_satisfies(model)));
    compute_refinement(model);
    // a round it gains nothing in makes it sit out 1, 3, 7 rounds
    if (cconf.sls_flips && refinement.size() > 1 && sls_skip) sls_skip--;
    else if (cconf.sls_flips && refinement.size() > 1) {
        const size_t before = refinement.size();
        sls(model);
        SLOW_DEBUG_DO(assert(model_satisfies(model)));
        compute_refinement(model);
        assert(refinement.size() <= before);
        stats.sls_removed += before - refinement.size();
        if (refinement.size() < before) sls_backoff = 0;
        else sls_skip = sls_backoff = std::min<uint32_t>(sls_backoff * 2 + 1, 7);
    }
    if (sat_minim && refinement.size() > 1) {
        const size_t before = refinement.size();
        vector<uint32_t> false_helper_idxs;
        for (const auto& h : refinement) false_helper_idxs.push_back(helper_idx(h));
        model = minimizer.minimize(model, assumps, false_helper_idxs,
                [&](vector<Lit>& assumptions) { return solve(y_solver, &assumptions); },
                [&] { return out_of_ticks(); });
        assert(assumps.size() == num_x);
        SLOW_DEBUG_DO(assert(model_satisfies(model)));
        compute_refinement(model);
        assert(refinement.size() <= before);
        stats.minim_removed += before - refinement.size();
    }
    // progress: the X at hand satisfies every x part named, so it is now ruled out
    SLOW_DEBUG_DO(for (const auto& h : refinement) {
        assert(h.var() >= helper_base && helper_idx(h) < helpers.size());
        const auto& xp = helpers[helper_idx(h)].x_part;
        assert(std::any_of(xp.begin(), xp.end(), [&](const Lit l) { return model[solver_var[l.var()]] == boolToLBool(!l.sign()); }));
    });
    stats.ref_lits += refinement.size();
    if (cconf.need_funs) {
        refinements.push_back(refinement);
        for (const auto& v : y_vars) ref_models.push_back(model[solver_var[v]] == l_True);
    }
    stats.refine_time += cpuTime() - refine_start;
    if (!y_def_cls.empty()) {
        const double y_def_start = cpuTime();
        for (const auto& v : y_vars) defs_in_x.val[v] = model[solver_var[v]];
        aig_refs.push_back(y_def_cls_hold(defs_in_x));
        if (aig_refs.back()->type != AIGT::t_const) refinement.push_back(~enc_x.encode(aig_refs.back()));
        else assert(!aig_refs.back().neg);
        stats.y_def_time += cpuTime() - y_def_start;
    }
    // the cofactor is one more helper: alone, it is all of them
    budget_used += frac_squared(refinement.size(), helpers.size() + !y_def_cls.empty());
    x_solver.add_clause(refinement);
}

// The CEGAR loop: x_solver proposes an X, y_solver finds it a Y or proves there is none
CoverComponent::Result CoverComponent::cegar_run() {
    assert(stats.rounds == 0);
    Result result;
    auto done = [&](const lbool ret) {
        result.ret = finish(ret);
        return std::move(result);
    };
    stats.start_time = cpuTime();
    x_solver.set_no_lucky();
    y_solver.set_no_lucky();
    x_solver.set_no_congruence();
    y_solver.set_no_congruence();
    y_solver.set_decide(false);
    add_vars_and_cls();
    tie_defs();
    add_helpers();
    if (sat_minim) minimizer = RefinementMinimizer(y_solver, split_cls, helpers.size(), cconf);
    set_phases();
    if (cconf.sls_flips) { setup_flip(); setup_sls(); }
    stats.setup_time = cpuTime() - stats.start_time;

    if (cconf.no_y == NoY::stop && !cconf.assume_outer && x_cls_cex(result.cex)) return done(l_False);
    for (const auto& cl : x_cls_solver) x_solver.add_clause(cl);
    for (; budget_used < cconf.budget && !out_of_ticks(); stats.rounds++) {
        if (stats.rounds && stats.rounds % cconf.stats_every == 0) print_stats("progress");
        const auto x_ret = timed(stats.x_time, [&] { return solve(x_solver); });
        if (x_ret == l_Undef) break;
        if (x_ret == l_False) {
            if (cconf.need_funs) timed(stats.funs_time, [&] { build_funs(result.funs); return 0; });
            // a function of X is tied to its def here, which these clauses may be what enforce
            result.every_x_has_y = stats.num_cubes == 0 && x_side.size() == num_x;
            return done(l_True);
        }
        assumps.clear();
        for (uint32_t i = 0; i < num_x; i++) assumps.emplace_back(solver_var[x_side[i]], x_solver.get_model()[solver_var[x_side[i]]] != l_True);
        const auto y_ret = timed(stats.y_time, [&] { return solve(y_solver, &assumps); });
        if (y_ret == l_Undef) break;
        if (y_ret == l_False) {
            if (cconf.no_y == NoY::stop) {
                cex_from_x_solver(result.cex);
                return done(l_False);
            }
            block_no_y_cube();
            if (cconf.no_y == NoY::keep && stats.num_cubes > cconf.max_cubes) return done(l_Undef);
            continue;
        }
        refine();
    }
    return done(l_Undef);
}

Components ArjunInt::split_into_components(const CoverProblem& problem, const Cls& cls) {
    Components ret;
    auto& components = ret.comps;
    auto& x_cls = ret.x_cls;
    auto& on_x_side = ret.on_x_side;
    const uint32_t num_vars = problem.size();
    const auto [state, defined, unconstrained] = CoverComponent::classify_defined(problem, cls);
    on_x_side.assign(num_vars, 0);
    for (uint32_t v = 0; v < num_vars; v++) if (problem.is_x[v] || state[v] == CoverComponent::VarKind::fun_of_x) on_x_side[v] = 1;

    UnionFind uf(num_vars);
    auto first_y = [&](const vector<Lit>& cl) {
        for (const auto& l : cl) if (!on_x_side[l.var()]) return l.var();
        return CoverComponent::none;
    };
    for (const auto& cl : cls) {
        const uint32_t first = first_y(cl);
        for (const auto& l : cl) if (!on_x_side[l.var()]) uf.join(l.var(), first);
    }
    for (const auto& v : defined) if (state[v] == CoverComponent::VarKind::y) {
        set<uint32_t> deps;
        AIG::get_dependent_vars(problem.def[v], deps, v);
        for (const auto& d : deps) if (!on_x_side[d]) uf.join(d, v);
    }
    vector<uint32_t> comp_of(num_vars, CoverComponent::none);
    for (const auto& cl : cls) {
        const uint32_t first = first_y(cl);
        if (first == CoverComponent::none) { x_cls.push_back(cl); continue; }
        uint32_t& c = comp_of[uf.find(first)];
        if (c == CoverComponent::none) {
            c = components.size();
            components.emplace_back();
        }
        components[c].push_back(cl);
    }
    assert(std::accumulate(components.begin(), components.end(), x_cls.size(),
        [](const size_t s, const auto& comp) { return s + comp.size(); }) == cls.size());
    // x_cls are over the x side only, and no y is in two components
    SLOW_DEBUG_DO({
        for (const auto& cl : x_cls) for (const auto& l : cl) assert(on_x_side[l.var()]);
        vector<uint32_t> comp_of_y(num_vars, CoverComponent::none);
        for (uint32_t c = 0; c < components.size(); c++) for (const auto& cl : components[c]) for (const auto& l : cl) {
            if (on_x_side[l.var()]) continue;
            assert(comp_of_y[l.var()] == CoverComponent::none || comp_of_y[l.var()] == c);
            comp_of_y[l.var()] = c;
        }
    });
    return ret;
}

// The ys of different components are disjoint: a clause goes iff it has a
// gone y. The rest keep their order, which the counter is sensitive to
int64_t ArjunInt::rewrite_cnf_with_cubes(SimplifiedCNF& cnf, const vector<char>& gone, Cls&& cubes) {
    assert(gone.size() >= cnf.nVars());
    for (const auto& v : cnf.get_sampl_vars()) assert(!gone[v]);
    if (cubes.empty() && std::none_of(gone.begin(), gone.end(), [](const char g) { return g; })) return 0;
    const auto has_gone = [&](const vector<Lit>& cl) {
        return std::any_of(cl.begin(), cl.end(), [&](const Lit l) { return gone[l.var()]; }); };
    Cls kept;
    for (const auto& cl : cnf.get_clauses()) if (!has_gone(cl)) kept.push_back(cl);
    for (auto& cl : cubes) kept.push_back(std::move(cl));
    const int64_t removed = (int64_t)cnf.get_clauses().size() - (int64_t)kept.size();
    SLOW_DEBUG_DO(for (const auto& cl : kept) for (const auto& l : cl) assert(!gone[l.var()]));
    Cls red;
    for (const auto& cl : cnf.get_red_clauses()) if (!has_gone(cl)) red.push_back(cl);
    vector<uint32_t> opt_sampl;
    for (const auto& v : cnf.get_opt_sampl_vars()) if (!gone[v]) opt_sampl.push_back(v);
    cnf.set_all_clauses(std::move(kept), std::move(red));
    cnf.set_opt_sampl_vars(opt_sampl);
    return removed;
}
