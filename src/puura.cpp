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

#include <cryptominisat5/cryptominisat.h>
#include <cstdint>
#include <memory>
#include <vector>
#include <iostream>
#include <iomanip>
#include <string>

#include <sbva/sbva.h>
#include <cadiback.h>
#include "time_mem.h"
#include "puura.h"
#include "arjun.h"
#include "constants.h"

using namespace ArjunNS;
using namespace ArjunInt;
using namespace CMSat;
using std::vector;
using std::set;
using std::unique_ptr;
using namespace CMSat;
using std::vector;
using std::setw;
using std::setprecision;
using std::string;
using std::unique_ptr;

Puura::Puura(const Config& _conf) : conf(_conf) {}
Puura::~Puura() = default;

void Puura::backbone(SimplifiedCNF& cnf, int64_t max_confl) {
    double my_time = cpuTime();
    // with need_aig a zero weight must not remove models (see set_zero_weight_lits)
    if (cnf.get_weighted() && !cnf.get_need_aig()) {
        for(const auto& v: cnf.get_opt_sampl_vars()) {
            Lit l(v, false);
            if (cnf.get_lit_weight(l)->is_zero()) cnf.add_clause({~l});
            if (cnf.get_lit_weight(~l)->is_zero()) cnf.add_clause({l});
        }
    }
    auto solver = fill_solver(cnf);
    string str = "clean-cls, must-scc-vrepl, full-probe, must-scc-vrepl, must-renumber";
    solver->simplify(nullptr, &str);
    solver->set_verbosity(conf.verb);
    bool backbone_done = cnf.get_backbone_done();
    solver->backbone_simpl(max_confl, backbone_done);
    cnf.set_backbone_done(backbone_done);

    auto lits = solver->get_zero_assigned_lits();
    for(const auto& l: lits) {
        cnf.add_clause({l});
        verb_print(3,"backbone inserting : " << l);
    }
    verb_print(2, "backbone inserted: " << lits.size() << " T: " << (cpuTime() - my_time));
    verb_print(1, "[arjun-backbone] done, T: " << (cpuTime() - my_time));
}

namespace {

// The CMS of `develop` has no such log
template<class S> constexpr bool can_log = requires(S& s, FILE* f) { s.set_xlrup_del_reasons(f, true); };
template<class S> void start_log(S& solver, FILE* f) {
    if constexpr (can_log<S>) solver.set_xlrup_del_reasons(f, true);
}

class LogFile {
public:
    LogFile(const std::shared_ptr<CertifyLogs>& _logs, const SimplifiedCNF& cnf) : logs(_logs) {
        if (!logs || !can_log<SATSolver>) return;
        log.fname = logs->prefix + ".cms" + std::to_string(logs->logs.size());
        file = fopen(log.fname.c_str(), "wb");
        if (!file) return;
        // of those that are equal, the one that the proof has: see Output::add_classes()
        const auto& proj = cnf.get_orig_sampl_vars();
        log.orig.resize(cnf.nVars(), 0);
        for (const auto& [v, eq] : cnf.get_new_to_orig_var_list()) {
            if (v >= cnf.nVars()) continue;
            const Lit l = *std::min_element(eq.begin(), eq.end(), [&](const Lit a, const Lit b) {
                const bool pa = proj.count(a.var()), pb = proj.count(b.var());
                return pa != pb ? pa : a < b; });
            log.orig[v] = l.sign() ? -(int)l.var() - 1 : (int)l.var() + 1;
        }
    }
    ~LogFile() { if (file) fclose(file); }
    LogFile(const LogFile&) = delete;
    LogFile& operator=(const LogFile&) = delete;
    FILE* get() const { return file; }
    // once the solver is gone
    void done() {
        if (!file) return;
        const bool written = !ferror(file);
        if (fclose(file) == 0 && written) logs->logs.push_back(std::move(log));
        else remove(log.fname.c_str());
        file = nullptr;
    }

private:
    std::shared_ptr<CertifyLogs> logs;
    CertifyLogs::Log log;
    FILE* file = nullptr;
};

}

std::unique_ptr<SATSolver> Puura::fill_solver(const SimplifiedCNF& cnf, FILE* log) const {
    auto solver = std::make_unique<SATSolver>();
    set_cms_opts(*solver, conf);
    solver->set_verbosity(conf.verb);
    solver->set_prefix("c o ");
    solver->set_find_xors(false);
    assert(solver->nVars() == 0); // Solver here is empty
    if (log) {
        start_log(*solver, log);
        solver->reserve_input_clause_ids(cnf.get_clauses().size());
    }

    // Inject original CNF
    solver->new_vars(cnf.nVars());
    for(const auto& cl: cnf.get_clauses()) solver->add_clause(cl);
    for(const auto& cl: cnf.get_red_clauses()) solver->add_red_clause(cl);
    return solver;
}

bool Puura::set_zero_weight_lits(const ArjunNS::SimplifiedCNF& cnf, std::unique_ptr<SATSolver>& solver) {
    if (!cnf.get_weighted()) return true;
    // With need_aig the defs describe the models of the input: a zero weight
    // must not remove any (ganak --compile, whose circuit is weight-independent)
    if (cnf.get_need_aig()) return true;
    for(uint32_t i = 0; i < cnf.nVars(); i++) {
        if (cnf.get_lit_weight(Lit(i, false))->is_zero()) {
            solver->add_clause({Lit(i, true)});
        }
        if (cnf.get_lit_weight(Lit(i, true))->is_zero()) {
            solver->add_clause({Lit(i, false)});
        }
    }
    return solver->okay();
}

SimplifiedCNF Puura::get_fully_simplified_renumbered_cnf(
    const SimplifiedCNF& cnf,
    const SimpConf simp_conf)
{
    SLOW_DEBUG_DO(cnf.check_red_cls_deriveable());
    const double my_time = cpuTime();
    if (cnf.get_need_aig()) {
        SLOW_DEBUG_DO(assert(cnf.defs_invariant()));
        auto vt = cnf.get_var_types(conf.verb, "start get_fully_simplified_renumbered_cnf");
        to_define = std::move(vt.to_define);
    }
    for(const auto& v: cnf.get_sampl_vars())
        verb_print(5, "[w-debug] orig sampl var: " << v+1);
    for(const auto& v: cnf.get_opt_sampl_vars())
        verb_print(5, "[w-debug] orig opt sampl var: " << v+1);

    print_cnf_shape("in", cnf);
    LogFile log(conf.certify_logs, cnf);
    auto solver = fill_solver(cnf, log.get());
    set_zero_weight_lits(cnf, solver);
    verb_print(3, "Running "<< __PRETTY_FUNCTION__);
    solver->set_renumber(true);
    solver->set_scc(true);
    if (conf.cms_glob_mult > 0) solver->set_orig_global_timeout_multiplier(conf.cms_glob_mult);
    set_up_sampl_vars_dont_elim(cnf);

    //Below works VERY WELL for: ProcessBean, pollard, track1_116.mcc2020_cnf
    //   and blasted_TR_b14_even3_linear.cnf.gz.no_w.cnf
    //with CMS ef6ea7e87e00bde50c0cce0c1e13a012191c4e1c and Arjun 5f2dfe814e07ee6ee0dde65b1350b5c343209ed0
    solver->set_varelim_check_resolvent_subs(false);
    solver->set_max_red_linkin_size(0);
    solver->set_do_subs_with_resolvent_clauses(simp_conf.do_subs_with_resolvent_clauses);
    /* solver->set_timeout_all_calls(100); */
    solver->set_weaken_time_limitM(simp_conf.weaken_limit);
    solver->set_oracle_get_learnts(simp_conf.oracle_vivify_get_learnts);
    solver->set_oracle_removed_is_learnt(1);
    solver->set_oracle_find_bins(conf.oracle_find_bins);
    solver->set_oracle_mult(simp_conf.oracle_mult);
    solver->set_bve(simp_conf.do_bve);
#ifndef OLD_CMS
    solver->set_distill_rem_level(simp_conf.distill_rem_level);
    solver->set_xor_gate_find_maxsize(simp_conf.xor_gate_find_maxsize);
    solver->set_varelim_occ_cutoff(simp_conf.bve_occ_cutoff);
    solver->set_varelim_occ_prod_cutoff(simp_conf.bve_occ_prod_cutoff);
    solver->set_varelim_max_cls_size(simp_conf.bve_cls_max_size);
    solver->set_varelim_sched_only_touched(simp_conf.bve_sched_only_touched);
    solver->set_varelim_tie_min_occ(simp_conf.bve_tie_min_occ);
    solver->set_backbone_ccnr_mems_limitM(simp_conf.backbone_ccnr_mems_limitM);
#endif
    // CMS runs cadiback, whose CaDiCaL takes its options from here
    CadiBack::set_cadical_option("lucky", simp_conf.backbone_lucky);
    if (!simp_conf.appmc) {
        solver->set_min_bva_gain(simp_conf.bve_grow_iter1);
        solver->set_occ_based_lit_rem_time_limitM(100);
        solver->set_bve_too_large_resolvent(simp_conf.bve_too_large_resolvent);
    } else {
        solver->set_occ_based_lit_rem_time_limitM(0);
    }

    string str;
    str = string("must-scc-vrepl, full-probe, sub-impl, sub-cls-with-bin, distill-cls-onlyrem, occ-backw-sub, occ-resolv-subs, occ-rem-with-orgates, occ-ternary-res, must-scc-vrepl, occ-bve, sub-impl, distill-cls-onlyrem, intree-probe, occ-backw-sub-str, sub-str-cls-with-bin, clean-cls, distill-cls, distill-bins, ");

    if (simp_conf.appmc) str = string("must-scc-vrepl, full-probe, sub-cls-with-bin, sub-impl, distill-cls-onlyrem, occ-resolv-subs, occ-backw-sub, occ-bve, intree-probe, occ-backw-sub-str, sub-str-cls-with-bin, clean-cls, distill-cls, distill-bins, ");
    if (simp_conf.puura_distill != 1)
        str = strip_distill_tokens(str, simp_conf.puura_distill == 2);
    string str_iter2 = str + string("occ-backw-sub, ");
    for (int i = 0; i < simp_conf.iter1; i++) {
        const double t = cpuTime();
        solver->simplify(&dont_elim, &str);
        print_stage(("iter1-" + std::to_string(i)).c_str(), solver.get(), t);
    }

    // Now doing Oracle
    string str2;
    bool backbone_done = cnf.get_backbone_done();
    if (!backbone_done && simp_conf.do_backbone_puura) {
        const double t_bb = cpuTime();
        solver->backbone_simpl(simp_conf.backbone_max_confl, backbone_done);
        print_stage("backbone", solver.get(), t_bb);
        string str_scc = "must-scc-vrepl, must-renumber";
        solver->simplify(&dont_elim, &str_scc);
    }
    if (backbone_done) {
        if (simp_conf.oracle_vivify && simp_conf.oracle_sparsify) str2 = "oracle-vivif-sparsify";
        else if (simp_conf.oracle_vivify) str2 = "oracle-vivif";
        else if (simp_conf.oracle_sparsify) str2 = "oracle-sparsify";
    } else {
        if (simp_conf.oracle_vivify && simp_conf.oracle_sparsify) str2 = "oracle-vivif-sparsify-mustfinish";
        else if (simp_conf.oracle_vivify) str2 = "oracle-vivif";
    }
    {
        const double t = cpuTime();
        solver->simplify(&dont_elim, &str2);
        print_stage("oracle", solver.get(), t);
    }

    // Now more expensive BVE, also RED linked in to occur
    if (!simp_conf.appmc) {
        int grow = simp_conf.bve_grow_iter2;
        if (simp_conf.bve_grow_iter2_large >= 0) {
            const uint32_t left = num_vars_left(solver.get());
            if (left > (uint32_t)simp_conf.bve_grow_iter2_large_vars) grow = simp_conf.bve_grow_iter2_large;
            verb_print(1, "[puura] vars left before iter2: " << left
                << " threshold: " << simp_conf.bve_grow_iter2_large_vars << " iter2 grow: " << grow);
        }
        solver->set_min_bva_gain(grow);
        solver->set_varelim_check_resolvent_subs(true);
    }
    solver->set_max_red_linkin_size(20);
    for (int i = 0; i < simp_conf.iter2; i++) {
        if (i >= 1) {
            solver->set_picosat_gate_limitK(400);
            solver->set_picosat_confl_limit(1000);
        }
        const double t = cpuTime();
        solver->simplify(&dont_elim, &str_iter2);
        print_stage(("iter2-" + std::to_string(i)).c_str(), solver.get(), t);
    }

    // Final cleanup -- renumbering, disconnected component removing, etc.
    str.clear();

    // one more sparisfy
    if (simp_conf.oracle_extra && simp_conf.oracle_sparsify && simp_conf.oracle_vivify) {
        string s;
        if (backbone_done) s = "oracle-vivif-fast, oracle-sparsify-fast";
        else s = "oracle-vivif-sparsify-mustfinish";
        solver->simplify(&dont_elim, &s);
    }
    if (simp_conf.oracle_extra && !simp_conf.appmc) {
        solver->set_min_bva_gain(0);
        string s_bve = "occ-bve";
        const double t = cpuTime();
        solver->simplify(&dont_elim, &s_bve);
        print_stage("final-bve", solver.get(), t);
    }

    str += string(", must-scc-vrepl, must-renumber,");
    solver->simplify(&dont_elim, &str);

    auto new_sampl_vars = cnf.get_sampl_vars();
    vector<uint32_t> new_empty_sampl_vars;

    auto prot = cnf.get_no_touch_cur();
    if (simp_conf.keep_empty_sampl) prot.insert(new_sampl_vars.begin(), new_sampl_vars.end());
    ArjunNS::clean_sampl_get_empties_prot(solver.get(), new_sampl_vars,
            new_empty_sampl_vars, prot);

    // Set up dont_elim
    if (!cnf.get_weighted()) {
      dont_elim.clear();
      for(uint32_t v: new_sampl_vars) dont_elim.emplace_back(v, false);
    } else {
      // don't eliminate anything but the empties from opt_sampl_vars
      set<Lit> tmp(dont_elim.begin(), dont_elim.end());
      for(uint32_t v: new_empty_sampl_vars) {
          tmp.erase(Lit(v, false));
          tmp.erase(Lit(v, true));
      }
      dont_elim.clear();
      for(const auto& l: tmp) dont_elim.push_back(l);
    }
    str = "occ-bve-empty, must-renumber";
    solver->simplify(&dont_elim, &str);
    verb_print(1, "[puura] new_empty_sampl_vars size: " << new_empty_sampl_vars.size());

    // Return final one
    auto ret_cnf = cnf.get_cnf(solver, new_sampl_vars, new_empty_sampl_vars, conf.verb);
    solver.reset();
    log.done();
    ret_cnf.set_backbone_done(backbone_done);
    print_cnf_shape("out", ret_cnf);
    ret_cnf.check_no_touch_mapping();
    if (cnf.get_need_aig()) {
        auto [input_vars2, to_define2, backward_defined2] = ret_cnf.get_var_types(conf.verb >= 2 ? conf.verb : 0, "end get_fully_simplified_renumbered_cnf");
        verb_print(1, COLRED "[puura] Done. final vars: " << ret_cnf.nVars()
            << " final cls: " << ret_cnf.get_clauses().size()
            << " defined: " << to_define.size() - to_define2.size()
            << " still to-define: " << to_define2.size()
            << " T: " << setprecision(2) << setw(2) << (cpuTime() - my_time));
    } else {
        verb_print(1, COLRED "[puura] Done. final vars: " << ret_cnf.nVars()
            << " final cls: " << ret_cnf.get_clauses().size()
            << " T: " << setprecision(2) << setw(2) << (cpuTime() - my_time));
    }
    SLOW_DEBUG_DO(ret_cnf.check_red_cls_deriveable());
    return ret_cnf;
}

//Shape of the CNF, printed on the way in and out of puura. On circuit-like
//inputs the interesting part is the clause-length profile: a definition chain
//is nearly all binaries and ternaries, and BVE only unrolls it while that stays
//true.
//Drop distillation tokens from a strategy string, keeping the rest in order.
//only_before_bve keeps the ones that run after the first occ-bve: distillation
//rewrites the very clauses BVE reads as gate definitions, so on a circuit CNF
//it is worth deleting only the passes that get to the formula first.
string Puura::strip_distill_tokens(const string& strat, bool only_before_bve) {
    string out;
    size_t at = 0;
    bool past_bve = false;
    while (at < strat.size()) {
        size_t end = strat.find(',', at);
        if (end == string::npos) end = strat.size();
        string tok = strat.substr(at, end-at);
        size_t b = tok.find_first_not_of(" \t");
        size_t e = tok.find_last_not_of(" \t");
        string trimmed = (b == string::npos) ? "" : tok.substr(b, e-b+1);
        if (trimmed.empty()) { at = end+1; continue; }
        const bool is_distill = trimmed.find("distill") != string::npos;
        if (!is_distill || (only_before_bve && past_bve)) out += trimmed + ", ";
        if (trimmed == "occ-bve") past_bve = true;
        at = end+1;
    }
    return out;
}

void Puura::print_cnf_shape(const char* name, const ArjunNS::SimplifiedCNF& cnf) {
    if (conf.verb < 1) return;
    uint64_t lits = 0, bins = 0, terns = 0, longs = 0;
    uint32_t max_sz = 0;
    for(const auto& cl: cnf.get_clauses()) {
        lits += cl.size();
        max_sz = std::max<uint32_t>(max_sz, cl.size());
        if (cl.size() == 2) bins++;
        else if (cl.size() == 3) terns++;
        else longs++;
    }
    const auto& cls = cnf.get_clauses();
    verb_print(1, "[puura-cnf] " << std::left << std::setw(18) << name << std::right
        << " vars: " << std::setw(7) << cnf.nVars()
        << " cls: " << std::setw(7) << cls.size()
        << " bin: " << std::setw(7) << bins
        << " tern: " << std::setw(7) << terns
        << " long: " << std::setw(7) << longs
        << " lits: " << std::setw(8) << lits
        << " avg-sz: " << std::fixed << std::setprecision(2)
        << (cls.empty() ? 0.0 : (double)lits/(double)cls.size())
        << " max-sz: " << max_sz
        << " sampl: " << cnf.get_sampl_vars().size());
}

uint32_t Puura::num_vars_left(CMSat::SATSolver* solver) const {
    uint32_t left = 0;
    for(uint32_t v = 0; v < solver->nVars(); v++) if (!solver->removed_var(v)) left++;
    return left;
}

void Puura::print_stage(const char* name, CMSat::SATSolver* solver, double stage_start) {
    if (conf.verb < 1) return;
    const uint32_t n = solver->nVars();
    const uint32_t removed = n - num_vars_left(solver);
    uint32_t left = 0;
    for(const auto& v: to_define) if (!solver->removed_var(v)) left++;

    uint64_t cls = 0, lits = 0, bins = 0, terns = 0, longs = 0;
    uint32_t max_sz = 0;
    {
        vector<CMSat::Lit> cl; bool is_xor, rhs;
        solver->start_getting_constraints(false, true);
        while (solver->get_next_constraint(cl, is_xor, rhs)) {
            if (is_xor) continue;
            cls++; lits += cl.size();
            max_sz = std::max<uint32_t>(max_sz, cl.size());
            if (cl.size() == 2) bins++; else if (cl.size() == 3) terns++; else longs++;
        }
        solver->end_getting_constraints();
    }

    verb_print(1, "[puura-stage] " << std::left << std::setw(18) << name << std::right
        << " vars: " << std::setw(7) << (n - removed) << "/" << n
        << " elimed: " << std::setw(7) << solver->get_elimed_vars().size()
        << " to-define-left: " << std::setw(7) << left << "/" << to_define.size()
        << " T: " << std::fixed << std::setprecision(2) << (cpuTime() - stage_start));
    verb_print(1, "[puura-stage] " << std::left << std::setw(18) << name << std::right
        << " cls: " << std::setw(7) << cls
        << " bin: " << std::setw(7) << bins
        << " tern: " << std::setw(7) << terns
        << " long: " << std::setw(7) << longs
        << " lits: " << std::setw(8) << lits
        << " avg-sz: " << std::fixed << std::setprecision(2)
        << (cls == 0 ? 0.0 : (double)lits/(double)cls)
        << " max-sz: " << max_sz);
}

void Puura::set_up_sampl_vars_dont_elim(const SimplifiedCNF& cnf) {
    assert(dont_elim.empty());
    if (cnf.get_weighted()) {
        for(uint32_t v: cnf.get_opt_sampl_vars()) {
            if (cnf.weight_set(v)) {
                verb_print(5, "[w-debug] dont_elim due to weight: " << v+1);
                dont_elim.emplace_back(v, false);
            }
        }
    }
    for(uint32_t v: cnf.get_sampl_vars()) dont_elim.emplace_back(v, false);
}

void Puura::run_sbva(SimplifiedCNF& cnf,
        int64_t sbva_steps, uint32_t sbva_cls_cutoff, uint32_t sbva_lits_cutoff,
        int sbva_tiebreak, uint32_t sbva_max_new_vars)
{
    if (sbva_steps == 0) return;
    assert(cnf.get_opt_sampl_vars_set());

    auto my_time = cpuTime();
    verb_print(1,
           std::left << setw(35) << "[arjun-sbva] entering SBVA with"
           << " vars: " << setw(7) << cnf.nVars() << setw(8) << " cls: " << cnf.get_clauses().size()
           << " opt sampl: " << cnf.get_opt_sampl_vars() .size());

    SBVA::Config sbva_conf;
    sbva_conf.steps = sbva_steps*1e3;
    sbva_conf.matched_cls_cutoff = sbva_cls_cutoff;
    sbva_conf.matched_lits_cutoff = sbva_lits_cutoff;
    sbva_conf.preserve_model_cnt = 1;
    sbva_conf.max_replacements = sbva_max_new_vars;
    if (conf.verb >= 3) sbva_conf.verbosity = 1;
    SBVA::CNF sbva;
    sbva.init_cnf(cnf.nVars(), sbva_conf);
    vector<int> tmp;
    for(const auto& cl: cnf.get_clauses()) {
        tmp.clear();
        for(const auto& l: cl) tmp.push_back((l.var()+1) * (l.sign() ? -1 : 1));
        sbva.add_cl(tmp);
    }
    sbva.finish_cnf();
    assert(sbva_tiebreak == 0 || sbva_tiebreak == 1);
    sbva.run(sbva_tiebreak == 1 ? SBVA::Tiebreak::ThreeHop : SBVA::Tiebreak::None);
    uint32_t ncls;
    uint32_t nvars;
    auto ret = sbva.get_cnf(nvars, ncls);
    cnf.replace_clauses_with(ret, nvars, ncls);

    verb_print(1,
           std::left << setw(35) << "[arjun-sbva] exited SBVA with"
           << " vars: " << setw(7) << cnf.nVars() << setw(8) << " cls: " << cnf.get_clauses().size());
    verb_print(1, "[arjun-sbva] K steps remaining: " << std::setprecision(2) << std::fixed
           << (double)sbva_conf.steps/1000.0
           << " T-out: " << (sbva_conf.steps <= 0 ? "Yes" : "No")
           << " T: " << std::setprecision(2) << std::fixed
           << (cpuTime() - my_time));
}
