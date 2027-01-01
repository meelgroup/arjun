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


#include <algorithm>
#include <cstdint>
#include <numeric>
#include <limits>
#include <iomanip>
#include <sstream>
#include <unordered_set>
#include <sbva/sbva.h>

#include "arjun.h"
#include "config.h"
#include "backward.h"
#include "cover_synth.h"
#include "certify.h"
#include "cms_log.h"
#include "cover_drop.h"
#include "minimize.h"
#include "GitSHA1.h"
#include "puura.h"
#include "extend.h"
#include "time_mem.h"
#include "constants.h"
#include "verilog.h"
#include "autarky.h"
#include "unate_def.h"
#include "cegr.h"
#include "brute_force_synth.h"
#include "metasolver.h"
#include "aig_rewrite.h"
#include "aig_to_cnf.h"
#include "constants.h"

using namespace ArjunInt;
using namespace ArjunNS;
using namespace CMSat;
using std::vector;
using std::set;
using std::map;
using std::string;
using std::unique_ptr;
using std::cout;
using std::cerr;
using std::endl;
using std::unordered_set;
using std::unordered_map;

#if defined _WIN32
    #define DLL_PUBLIC __declspec(dllexport)
#else
    #define DLL_PUBLIC __attribute__ ((visibility ("default")))
    #define DLL_LOCAL  __attribute__ ((visibility ("hidden")))
#endif

#define set_get_macro(TYPE, NAME) \
DLL_PUBLIC void Arjun::set_##NAME (TYPE NAME) \
{ \
    arjdata->conf.NAME = NAME; \
} \
DLL_PUBLIC TYPE Arjun::get_##NAME () const \
{ \
    return arjdata->conf.NAME; \
} \

namespace ArjunNS {
    struct ArjPrivateData {
        Config conf;
    };
}

using namespace ArjunNS;
using std::make_shared;
using std::stringstream;
using std::function;
using std::tuple;
using std::ifstream;
using std::ofstream;
using std::numeric_limits;

DLL_PUBLIC uint64_t AIG::next_nid() {
    static uint64_t counter = 0;
    return ++counter;
}

DLL_PUBLIC uint64_t AIG::next_visit_epoch() {
    static uint64_t counter = 0;
    return ++counter;
}

DLL_PUBLIC Arjun::Arjun() { arjdata = new ArjPrivateData; }
DLL_PUBLIC Arjun::~Arjun() { delete arjdata; }
DLL_PUBLIC string Arjun::get_sbva_version_sha1() {
    return SBVA::get_version_sha1();
}

DLL_PUBLIC string Arjun::get_version_sha1() {
    return ArjunIntNS::get_version_sha1();
}

DLL_PUBLIC string Arjun::get_thanks_info(const char* prefix) {
    stringstream ss;
    ss << prefix << "Using ideas by JM Lagniez, and Pierre Marquis" << endl;
    ss << prefix << "    from paper: Improving Model Counting [..] IJCAI 2016" << endl;
    ss << prefix << "Using ideas by M. Janota and J. Marques-Silva" << endl;
    ss << prefix << "    from paper: Abstraction-Based Algorithm for 2QBF, SAT 2011" << endl;
    ss << prefix << "Using ideas by J. Brauer, A. King, and J. Kriener" << endl;
    ss << prefix << "    from paper: Existential Quantification as Incremental SAT, CAV 2011";
    return ss.str();
}

DLL_PUBLIC string Arjun::get_solver_version_sha1() {
    return CMSat::SATSolver::get_version_sha1();
}

DLL_PUBLIC string Arjun::get_solver_thanks_info(const char* prefix) {
    return CMSat::SATSolver::get_thanks_info(prefix);
}

DLL_PUBLIC string Arjun::get_compilation_env() {
    return ArjunIntNS::get_compilation_env();
}

DLL_PUBLIC void Arjun::standalone_minimize_indep(SimplifiedCNF& cnf, const InterpConf& iconf, bool all_indep) {
    Minimize common(arjdata->conf, iconf);
    common.run_minimize(cnf, all_indep);
}

DLL_PUBLIC Arjun::IndepInfo Arjun::standalone_minimize_indep_info(SimplifiedCNF& cnf, const InterpConf& iconf, bool all_indep) {
    Minimize common(arjdata->conf, iconf);
    return common.run_minimize_info(cnf, all_indep);
}

DLL_PUBLIC lbool Arjun::standalone_cover(SimplifiedCNF& cnf, const CoverConf& cover_conf, vector<lbool>& cex) {
    CoverSynth cover(arjdata->conf, cover_conf, cnf);
    return cover.run(cex);
}

DLL_PUBLIC int64_t Arjun::standalone_cover_drop(SimplifiedCNF& cnf, const ElimToFileConf& etof_conf) {
    // A weighted opt sampling var is defined by the sampling vars: with it in
    // X the count is the same, and a component that defines it never goes
    vector<uint32_t> univ = cnf.get_sampl_vars();
    if (etof_conf.cover_drop_weighted_as_x && cnf.get_weighted()) {
        std::set<uint32_t> sampl(univ.begin(), univ.end());
        for (const auto& v : cnf.get_opt_sampl_vars())
            if (!sampl.count(v) && cnf.weight_set(v)) univ.push_back(v);
    }
    std::set<uint32_t> gate_def;
    if (cnf.get_opt_sampl_vars_set()) {
        const double my_time = cpuTime();
        const InterpConf iconf;
        Extend extend(arjdata->conf, iconf);
        gate_def = extend.gate_defined(cnf);
        verb_print2(1, "[cover-drop] gate defined vars: " << gate_def.size() << " of " << cnf.nVars()
                << " T: " << std::setprecision(2) << std::fixed << (cpuTime() - my_time));
    }
    CoverDrop cover(arjdata->conf, cnf, univ, etof_conf, gate_def);
    return cover.run();
}

DLL_PUBLIC void Arjun::set_certify_log(const std::string& prefix) {
    arjdata->conf.certify_logs = std::make_shared<CertifyLogs>(CertifyLogs{.prefix = prefix});
}

DLL_PUBLIC bool Arjun::standalone_certify(const SimplifiedCNF& cnf, const vector<vector<Lit>>& input,
        const bool unsat, const std::string& fname, std::string& err, Certified* certified) {
    return write_certificate(cnf, input, unsat, fname, arjdata->conf, err, certified);
}

DLL_PUBLIC bool Arjun::standalone_certify_indep(const SimplifiedCNF& cnf, const vector<vector<Lit>>& input,
        const bool unsat, const vector<uint32_t>& sampl, const IndepInfo& minimized, const std::string& fname, std::string& err) {
    const IndepChange change{sampl, minimized};
    return write_certificate(cnf, input, unsat, fname, arjdata->conf, err, nullptr, &change);
}

DLL_PUBLIC void Arjun::standalone_autarky(SimplifiedCNF& cnf) {
    Autarky autarky(arjdata->conf);
    autarky.find_autarkies(cnf);
}

DLL_PUBLIC void Arjun::standalone_backward_round_synth(SimplifiedCNF& cnf, const InterpConf& iconf) {
    Backward common(arjdata->conf, iconf);
    common.backward_round_synth(cnf);
}

DLL_PUBLIC void Arjun::standalone_extend_synth(SimplifiedCNF& cnf, const InterpConf& iconf) {
    Extend extend(arjdata->conf, iconf);
    extend.extend_synth(cnf);
}

DLL_PUBLIC void Arjun::standalone_extend_sampl_set(SimplifiedCNF& cnf, const InterpConf& iconf)
{
    Extend extend(arjdata->conf, iconf);
    extend.extend_round(cnf);
}

DLL_PUBLIC bool Arjun::standalone_check_extend(const SimplifiedCNF& cnf, const InterpConf& iconf)
{
    Extend extend(arjdata->conf, iconf);
    return extend.check_extend(cnf);
}

DLL_PUBLIC SimplifiedCNF Arjun::standalone_get_simplified_cnf(
                const SimplifiedCNF& cnf, const SimpConf& simp_conf)
{
    Puura puura(arjdata->conf);
    return puura.get_fully_simplified_renumbered_cnf(cnf, simp_conf);
}

DLL_PUBLIC SimplifiedCNF Arjun::standalone_cegr(SimplifiedCNF&& cnf, const CegrConf& mconf)
{
    // Restart loop: each round exits after "restart" repairs; its AIGs
    // seeds the next round (compacted, re-encoded). max_repairs is cumulative.
    std::map<uint32_t, aig_lit> guess;
    uint32_t round = 0;
    CegrStats cumul_stats;
    while (true) {
        CegrConf round_mconf = mconf;
        if (mconf.max_repairs != std::numeric_limits<int32_t>::max()) {
            assert(mconf.max_repairs > cumul_stats.tot_repaired);
            round_mconf.max_repairs = mconf.max_repairs - cumul_stats.tot_repaired;
        }

        // Run
        Cegr cegr(arjdata->conf, round_mconf, std::move(cnf));
        if (!guess.empty()) cegr.set_guess(std::move(guess));
        cnf = cegr.do_cegr();

        // Stats
        CegrStats stats = cegr.get_stats();
        if (round == 0) cumul_stats = stats;
        else cumul_stats += stats;

        // Check if done
        if (!cegr.restart_requested()) break;
        guess = cegr.export_formula_aigs();
        round++;
        verb_print2(1, COLYEL "[cegr-restart] round " << round
            << " done, tot repairs so far: " << cumul_stats.tot_repaired
            << "; compacting " << guess.size() << " AIGs and re-entering");

        // Debug dump AIGs
        if (!arjdata->conf.dump_restart_aig.empty()) {
            // deep_clone so map_aigs_to_orig does not disturb the live guess.
            SimplifiedCNF dcnf = cnf;
            std::vector<aig_lit> aigs(cnf.nVars(), aig_lit());
            for (const auto& [y, a] : guess) aigs[y] = a;
            auto aigs_copy = AIG::deep_clone_vec(aigs);
            dcnf.map_aigs_to_orig(aigs_copy, cnf.nVars());
            const std::string base = arjdata->conf.dump_restart_aig
                + "-restart" + std::to_string(round);
            dcnf.write_aig_defs_to_file(base + ".aig");
            dcnf.write_aig_def_to_verilog(base + ".v");
        }
    }

    if (arjdata->conf.verb >= 1 && cnf.all_ys_defined()) {
        cumul_stats.print_stats(COLRED " Done. ");
    }
    return cnf;
}

DLL_PUBLIC SimplifiedCNF Arjun::standalone_brute_force_synth(SimplifiedCNF&& cnf, const BruteForceConf& bf_conf, const InterpConf& iconf)
{
    BruteForceSynth ss(arjdata->conf, bf_conf, iconf, std::move(cnf));
    return ss.do_synth();
}

DLL_PUBLIC void Arjun::standalone_unate_def(SimplifiedCNF& cnf)
{
    Unate unate(arjdata->conf);
    unate.synthesis_unate_def(cnf);
}

DLL_PUBLIC void Arjun::standalone_sbva(SimplifiedCNF& orig,
            int64_t sbva_steps, uint32_t sbva_cls_cutoff, uint32_t sbva_lits_cutoff,
            int sbva_tiebreak, uint32_t sbva_max_new_vars)
{
    Puura puura(arjdata->conf);
    puura.run_sbva(orig, sbva_steps, sbva_cls_cutoff, sbva_lits_cutoff, sbva_tiebreak,
            sbva_max_new_vars);
}

DLL_PUBLIC void Arjun::standalone_backbone(SimplifiedCNF& cnf, int64_t max_confl) {
    Puura puura(arjdata->conf);
    puura.backbone(cnf, max_confl);
}

DLL_PUBLIC void Arjun::standalone_elim_to_file(SimplifiedCNF& cnf,
        const ElimToFileConf& etof_conf, const SimpConf& simp_conf, const InterpConf& iconf) {
    SLOW_DEBUG_DO(cnf.check_red_cls_deriveable());
    cnf.remove_equiv_weights();
    cnf = standalone_get_simplified_cnf(cnf, simp_conf);
    if (etof_conf.do_autarky) standalone_autarky(cnf);
    if (etof_conf.cover_drop_mticks > 0) standalone_cover_drop(cnf, etof_conf);
    cnf.remove_equiv_weights();
    auto simp_conf2 = simp_conf;
    simp_conf2.bve_grow_iter1 = 0;
    simp_conf2.bve_grow_iter2 = 0;
    simp_conf2.bve_grow_iter2_large = -1;
    simp_conf2.iter1 = 1;
    simp_conf2.iter2 = 1;
    simp_conf2.bve_too_large_resolvent = simp_conf.bve_too_large_resolvent2;
    simp_conf2.oracle_mult = simp_conf.oracle_mult * simp_conf.oracle_mult_pass2;
    cnf = standalone_get_simplified_cnf(cnf, simp_conf2);
    if (etof_conf.num_sbva_steps > 0)
        standalone_sbva(cnf, etof_conf.num_sbva_steps,
                etof_conf.sbva_cls_cutoff, etof_conf.sbva_lits_cutoff, etof_conf.sbva_tiebreak,
                etof_conf.sbva_max_new_vars);
    if (etof_conf.all_indep) {
        vector<uint32_t> all_vars;
        all_vars.reserve(cnf.nVars());
        for(uint32_t i = 0; i < cnf.nVars(); i++) all_vars.push_back(i);
        cnf.set_opt_sampl_vars(all_vars);
    } else {
        if (etof_conf.do_extend_indep && cnf.get_opt_sampl_vars().size() != cnf.nVars())
            standalone_extend_sampl_set(cnf, iconf);
    }
    cnf.remove_equiv_weights();
    if (etof_conf.do_renumber) cnf.renumber_sampling_vars_for_ganak();
    SLOW_DEBUG_DO(cnf.check_red_cls_deriveable());
}

DLL_PUBLIC void SimplifiedCNF::get_bve_mapping(SimplifiedCNF& scnf, unique_ptr<CMSat::SATSolver>& solver,
        const uint32_t verb) const {
    vector<uint32_t> elimed_vars = solver->get_elimed_vars();
    const auto new_to_orig_var = get_new_to_orig_var();
    SLOW_DEBUG_DO(assert(defs_invariant()));

    // We are all in NEW here. So we need to map back to orig, both the
    // definition and the target
    const auto map_cl_to_orig = [&new_to_orig_var](const vector<vector<CMSat::Lit>>& def) {
        vector<vector<CMSat::Lit>> ret;
        for(const auto& cl: def) {
            vector<CMSat::Lit> new_cl;
            for(const auto& l: cl) {
                assert(new_to_orig_var.count(l.var()) && "Must be in the new var set");
                const CMSat::Lit l2 = new_to_orig_var.at(l.var());
                new_cl.push_back(l2 ^ l.sign());
            }
            ret.push_back(new_cl);
        }
        return ret;
    };

    for(const auto& target: elimed_vars) {
        const auto def = solver->get_cls_defining_var(target);
        const auto orig_def = map_cl_to_orig(def);
        const auto orig_target = new_to_orig_var.at(target);
        if (orig_sampl_vars.count(orig_target.var())) {
            assert(def.empty() && "When elminating orig sampling vars, they MUST be empty, that's all we allow to be elimed");
            if (verb >= 3) cout << "c o Elimed empty sampling orig var: " << orig_target << endl;
            continue;
        }
        if (verb >= 3)
            cout << "c o [bve-aig] setting aig for orig elimed var: " << orig_target << " def size: " << def.size() << endl;

        uint32_t pos = 0;
        uint32_t neg = 0;
        for(const auto& cl: orig_def) {
            bool found_this_cl = false;
            for(const auto& l: cl) {
                if (l.var() != orig_target.var()) continue;
                found_this_cl = true;
                if (l.sign()) neg++;
                else pos++;
            }
            assert(found_this_cl);
        }
        bool sign = neg > pos;

        aig_lit overall;
        for(const auto& cl: orig_def) {
            auto current = scnf.aig_mng.new_const(true);

            // Make sure only one side is used, the smaller side
            bool ok = false;
            for(const auto& l: cl) {
                if (l.var() == orig_target.var()) {
                    if (l.sign() == sign) ok = true;
                    break;
                }
            }
            if (!ok) continue;

            for(const auto& l: cl) {
                if (l.var() == orig_target.var()) continue;
                auto aig = AIG::new_lit(~l);
                current = AIG::new_and(current, aig);
            }
            if (overall == nullptr) overall = current;
            else overall = AIG::new_or(overall, current);
        }
        if (overall == nullptr) overall = scnf.aig_mng.new_const(false);
        // orig_def is over orig lits already, orig_target's sign included
        if (sign) overall = AIG::new_not(overall);

        scnf.defs[orig_target.var()] = overall;
        if (verb >= 5)
            cout << "c o [bve-aig] set aig for var: " << orig_target << " from bve elim: " << overall << endl;
    }

    // Finally, set defs for replaced vars that are elimed
    const auto pairs = solver->get_all_binary_xors(); // [replaced, replaced_with]
    map<uint32_t, vector<CMSat::Lit>> var_to_lits_it_replaced;
    for(const auto& [orig, replacement] : pairs) {
        var_to_lits_it_replaced[replacement.var()].push_back(orig ^ replacement.sign());
    }

    // If an orig sampl var got replaced by a non-orig sampl var, flip it around so
    // the orig var defines the others, then add the new replacing var as "elimed".
    vector<uint32_t> add_elimed;
    for(const auto& elimed: elimed_vars) {
        const auto orig_replacing = new_to_orig_var.at(elimed);
        if (orig_sampl_vars.count(orig_replacing.var())) continue;

        Lit bad_lit = lit_Undef;
        for(const auto& lit_replaced: var_to_lits_it_replaced[elimed]) {
            const auto orig_replaced = new_to_orig_var.at(lit_replaced.var()) ^ lit_replaced.sign();
            if (orig_sampl_vars.count(orig_replaced.var())) {
                bad_lit = lit_replaced;
                break;
            }
        }
        if (bad_lit == lit_Undef) continue;

        if (verb >= 3) cout << "c o [bve-aig] Flipping around. Offending elimed orig var: " << orig_replacing << endl;
        const vector<Lit> replaced = var_to_lits_it_replaced.at(elimed);
        var_to_lits_it_replaced.erase(elimed);
        vector<Lit> new_replaced;
        for(const auto& l: replaced) {
            if (bad_lit != l) new_replaced.push_back(l^bad_lit.sign());
        }
        new_replaced.emplace_back(elimed, bad_lit.sign());
        var_to_lits_it_replaced[bad_lit.var()] = new_replaced;
        scnf.defs[orig_replacing.var()] = aig_lit();
        add_elimed.push_back(bad_lit.var());
    }
    for(const auto& v: add_elimed) elimed_vars.push_back(v);

    for(const auto& target: elimed_vars) {
        for(const auto& lit_replaced: var_to_lits_it_replaced[target]) {
            const auto orig_replacing = new_to_orig_var.at(target);
            const auto orig_replaced = new_to_orig_var.at(lit_replaced.var()) ^ lit_replaced.sign();
            if (verb >= 3)
                cout << "c o [bve-aig] replacing var: " << orig_replaced << " with aig of " << orig_replacing << endl;
            const auto aig = scnf.defs[orig_replacing.var()];
            if (orig_sampl_vars.count(orig_replaced.var()) && orig_sampl_vars.count(orig_replacing.var())) {
                // an X that breaks it has no Y: a 2QBF is then false
                if (scnf.defs[orig_replaced.var()] == nullptr)
                    scnf.defs[orig_replaced.var()] = AIG::new_lit(orig_replacing ^ orig_replaced.sign());
                continue;
            }
            if (aig == nullptr) {
                // The orig_replacing MUST be an orig sampling var
                assert(orig_sampl_vars.count(orig_replacing.var()) &&
                    "Replaced variable must be an original sampling var here");
                scnf.defs[orig_replaced.var()] = AIG::new_lit(orig_replacing ^ orig_replaced.sign());
            } else {
                assert(!orig_sampl_vars.count(orig_replacing.var()));
                assert(aig != nullptr);
                assert(scnf.defs[orig_replaced.var()] == nullptr);
                assert(!orig_sampl_vars.count(orig_replaced.var()) &&
                    "Replaced variable cannot be in the orig sampling set here -- we would have elimed what it got replaced with");
                if (orig_replaced.sign() ^ orig_replacing.sign()) scnf.defs[orig_replaced.var()] = AIG::new_not(aig);
                else scnf.defs[orig_replaced.var()] = aig;
            }
        }
    }
}

DLL_PUBLIC void SimplifiedCNF::get_fixed_values(
    SimplifiedCNF& scnf,
    unique_ptr<CMSat::SATSolver>& solver) const
{
    auto new_to_orig_var = get_new_to_orig_var();
    auto fixed = solver->get_zero_assigned_lits();
    assert(solver->okay());
    for(const auto& l: fixed) {
        if (l.var() >= nVars()) continue;
        Lit orig_lit = new_to_orig_var.at(l.var());
        orig_lit ^= l.sign();
        // scnf inherits defs, so a repeated round can revisit an already-fixed
        // var. It must carry exactly the constant we are about to set.
        const auto& cur = scnf.defs[orig_lit.var()];
        if (cur != nullptr) {
            assert(cur->type == AIGT::t_const && "Already-defined fixed var must be a constant");
            assert(cur.neg == orig_lit.sign() && "Already-defined fixed var has the wrong value");
            continue;
        }
        scnf.defs[orig_lit.var()] = scnf.aig_mng.new_const(!orig_lit.sign());
    }
}

DLL_PUBLIC void SimplifiedCNF::add_fixed_values(const vector<Lit>& fixed) {
    auto new_to_orig_var = get_new_to_orig_var();
    for(const auto& l: fixed) {
        if (l.var() >= nVars()) continue;
        Lit orig_lit = new_to_orig_var.at(l.var());
        orig_lit ^= l.sign();
        assert(defs[orig_lit.var()] == nullptr && "Variable must not already have a definition");
        defs[orig_lit.var()] = aig_mng.new_const(!orig_lit.sign());
    }
}

DLL_PUBLIC void SimplifiedCNF::map_aigs_to_orig(const vector<aig_lit>& aigs_orig, const uint32_t max_num_vars,
            std::optional<std::reference_wrapper<const std::map<uint32_t, CMSat::Lit>>> back_map) {
    const auto new_to_orig_var = get_new_to_orig_var();
    // Full rebuild: remap t_lit vars, propagating any sign flip onto edges
    // (signs live on edges, not nodes).
    std::unordered_map<const AIG*, aig_lit> cache;

    // Iterative post-order rebuild (recursion can overflow on deep interpolant
    // AIGs). Cache holds the rebuilt positive-edge form; outer sign applied on exit.
    auto build_node = [&](const AIG* src) {
        aig_lit pos_result;
        if (src->type == AIGT::t_lit) {
            Lit l = Lit(src->var, false);
            if (back_map.has_value()) {
                if(back_map->get().count(l.var()))
                    l = back_map->get().at(l.var()) ^ l.sign();
            }
            assert(l.var() < max_num_vars);
            l = new_to_orig_var.at(l.var()) ^ l.sign();
            pos_result = AIG::new_lit(l.var(), l.sign());
        } else if (src->type == AIGT::t_const) {
            pos_result = AIG::new_const(true);
        } else if (src->type == AIGT::t_and) {
            auto it_l = cache.find(src->l.get());
            auto it_r = cache.find(src->r.get());
            aig_lit lcp = (it_l != cache.end()) ? it_l->second : aig_lit();
            aig_lit rcp = (it_r != cache.end()) ? it_r->second : aig_lit();
            aig_lit lc(lcp.node, lcp.neg ^ src->l.neg);
            aig_lit rc(rcp.node, rcp.neg ^ src->r.neg);
            pos_result = AIG::new_and(lc, rc);
        } else {
            assert(false && "Unknown AIG type");
            std::exit(EXIT_FAILURE);
        }
        cache[src] = pos_result;
    };

    auto rebuild_iter = [&](const aig_lit& aig) -> aig_lit {
        if (aig == nullptr) return aig_lit();
        if (!cache.count(aig.get())) {
            struct Frame { const AIG* src; bool children_done; };
            std::vector<Frame> stack;
            stack.reserve(64);
            stack.push_back({aig.get(), false});
            while (!stack.empty()) {
                Frame& f = stack.back();
                const AIG* src = f.src;
                if (src == nullptr || cache.count(src)) { stack.pop_back(); continue; }
                if (src->type == AIGT::t_and && !f.children_done) {
                    f.children_done = true;
                    const AIG* ln = src->l.get();
                    const AIG* rn = src->r.get();
                    stack.push_back({rn, false});
                    stack.push_back({ln, false});
                } else {
                    build_node(src);
                    stack.pop_back();
                }
            }
        }
        auto it = cache.find(aig.get());
        aig_lit pos_result = (it != cache.end()) ? it->second : aig_lit();
        return aig_lit(pos_result.node, pos_result.neg ^ aig.neg);
    };

    vector<aig_lit> aigs;
    aigs.reserve(aigs_orig.size());
    for (const auto& a : aigs_orig) aigs.push_back(rebuild_iter(a));

    for(uint32_t v = 0; v < aigs.size(); ++v) {
        auto& aig = aigs[v];
        if (aig == nullptr) continue;

        auto l = new_to_orig_var.at(v);
        assert(defs[l.var()] == nullptr && "Variable must not already have a definition");
        assert(orig_sampl_vars.count(l.var()) == 0 && "Original sampling var cannot have definition via extend_synth or backward_round_synth");
        if (l.sign()) defs[l.var()] = AIG::new_not(aig);
        else defs[l.var()] = aig;
    }
}

DLL_PUBLIC void SimplifiedCNF::check_synth_funs_randomly() const {
    ifstream urandom("/dev/urandom", std::ios::in | std::ios::binary);
    uint64_t seed = 77;
    if (urandom) {
        urandom.read(reinterpret_cast<char*>(&seed), sizeof(seed));
        urandom.close();
    } else {
        cerr << "c o [synth-debug] could not open /dev/urandom, using default seed" << endl;
        exit(EXIT_FAILURE);
    }

    SATSolver samp_s;
    SATSolver s;
    samp_s.set_up_for_sample_counter(1000);
    samp_s.set_seed(seed);

    samp_s.new_vars(defs.size());
    s.new_vars(defs.size());
    for(const auto& cl: orig_clauses) {
        samp_s.add_clause(cl);
        s.add_clause(cl);
    }
    // no model: the defs promise nothing
    if (samp_s.solve() == l_False) return;

    uint32_t filled_defs = 0;
    uint32_t undefs = 0;
    uint32_t num_checks = 20;
    for (uint32_t check = 0; check < num_checks; ++check) {
        auto ret = samp_s.solve();
        release_assert(ret == l_True);
        auto model = samp_s.get_model();

        // fill in samp vars
        vector<CMSat::lbool> orig_vals(defs.size(), l_Undef);
        for(const auto& l: orig_sampl_vars) orig_vals[l] = model[l];
        auto vals = orig_vals;

        // a def of an orig sampl var is implied by the clauses: every model has it
        for(const auto& v: orig_sampl_vars) {
            if (defs[v] == nullptr) continue;
            vector<CMSat::lbool> others = orig_vals;
            others[v] = l_Undef;
            map<aig_lit, CMSat::lbool> c;
            release_assert(AIG::evaluate(others, defs[v], defs, c) == model[v]
                && "a def of an orig sampl var must hold in every model");
        }

        map<aig_lit, CMSat::lbool> cache;
        for(uint32_t v = 0; v < defs.size(); ++v) {
            if (orig_sampl_vars.count(v)) continue;
            if (defs[v] == nullptr) continue;

            lbool eval_aig = evaluate(orig_vals, v, cache);
            if (eval_aig == l_Undef) continue;
            /* cout << "[synth-debug] var: " << v+1 << " eval_aig: " << eval_aig << endl; */
            vals[v] = eval_aig;
            filled_defs++;
        }
        vector<Lit> assumptions;
        for(uint32_t v = 0; v < defs.size(); ++v) {
            if (vals[v] == l_Undef) {
                undefs++;
                continue;
            }
            assumptions.emplace_back(v, vals[v] == l_False);
        }
        auto ret2 = s.solve(&assumptions);
        release_assert(ret2 == l_True);
        /* cout << "c o [synth-debug] check " << check+1 << "/" << num_checks << " successful" << endl; */
    }
    cout << "c o [check_synth_funs_randomly] filled defs total: " << filled_defs << " undefs: " << undefs << " checks: " << num_checks << endl;
}

DLL_PUBLIC int SimplifiedCNF::check_synth_funs_sat() const {
    // Full semantic check (test-synth UNSAT-verify style): Tseitin-encode each
    // def[v] into a fresh y_hat_v (leaves substituted by y_hat_w for defined w),
    // then check F(x) ∧ ¬F(x, y_hat) is UNSAT. SAT means some def is wrong.
    SATSolver s;
    s.new_vars(defs.size());
    for (const auto& cl : orig_clauses) s.add_clause(cl);
    if (s.solve() == l_False) {
        cout << "c o [check_synth_funs_sat] orig CNF is UNSAT!" << endl;
        return -1;
    }

    // Solver with orig clauses + a y_hat_v per defined v (= def[v], leaves mapped
    // to y_hat_w for defined w, raw sampl vars otherwise).
    SATSolver check;
    check.new_vars(defs.size());
    for (const auto& cl : orig_clauses) check.add_clause(cl);

    // Per-v y_hat lit; unassigned if v has no def (no y_hat needed).
    std::vector<Lit> y_hat(defs.size(), lit_Undef);
    Lit true_lit;
    bool true_lit_set = false;

    // Recursive Tseitin encode of a def, mapping leaves to y_hat[leaf] when defined.
    std::function<Lit(const aig_lit&, std::map<aig_lit, Lit>&)> enc =
      [&](const aig_lit& a, std::map<aig_lit, Lit>& cache) -> Lit {
        assert(a != nullptr);
        auto it = cache.find(a);
        if (it != cache.end()) return it->second;
        Lit out;
        if (a->type == AIGT::t_const) {
            if (!true_lit_set) {
                check.new_var();
                true_lit = Lit(check.nVars() - 1, false);
                check.add_clause({true_lit});
                true_lit_set = true;
            }
            out = a.neg ? ~true_lit : true_lit;
        } else if (a->type == AIGT::t_lit) {
            // If this leaf is itself a defined var, substitute its y_hat.
            if (a->var < defs.size() && defs[a->var] != nullptr
                && y_hat[a->var] != lit_Undef) {
                out = y_hat[a->var] ^ a.neg;
            } else {
                out = Lit(a->var, a.neg);
            }
        } else {
            assert(a->type == AIGT::t_and);
            Lit l = enc(a->l, cache);
            Lit r = enc(a->r, cache);
            check.new_var();
            Lit g(check.nVars() - 1, false);
            check.add_clause({~g, l});
            check.add_clause({~g, r});
            check.add_clause({g, ~l, ~r});
            out = a.neg ? ~g : g;
        }
        cache[a] = out;
        return out;
    };

    // Process defs in some order where deps come first. Simple fixpoint:
    // loop over defs, encode those whose deps are all encoded.
    std::vector<bool> done(defs.size(), false);
    for (uint32_t v = 0; v < defs.size(); v++) {
        if (defs[v] == nullptr) { done[v] = true; continue; }
        if (orig_sampl_vars.count(v)) { done[v] = true; continue; }
    }
    bool progress = true;
    while (progress) {
        progress = false;
        for (uint32_t v = 0; v < defs.size(); v++) {
            if (done[v]) continue;
            // Check deps: walk def[v] collecting lit-vars, skip if any
            // dep is also defined but not yet encoded.
            std::set<uint32_t> deps;
            std::function<void(const aig_lit&, std::set<const AIG*>&)> collect =
              [&](const aig_lit& a, std::set<const AIG*>& seen) {
                if (!a || !seen.insert(a.get()).second) return;
                if (a->type == AIGT::t_lit) {
                    deps.insert(a->var);
                } else if (a->type == AIGT::t_and) {
                    collect(a->l, seen);
                    collect(a->r, seen);
                }
            };
            std::set<const AIG*> seen;
            collect(defs[v], seen);
            bool ready = true;
            for (uint32_t d : deps) {
                if (d < defs.size() && defs[d] != nullptr
                    && !done[d] && d != v) { ready = false; break; }
            }
            if (!ready) continue;
            check.new_var();
            y_hat[v] = Lit(check.nVars() - 1, false);
            std::map<aig_lit, Lit> cache;
            Lit out = enc(defs[v], cache);
            // y_hat_v <-> out
            check.add_clause({~y_hat[v], out});
            check.add_clause({y_hat[v], ~out});
            done[v] = true;
            progress = true;
        }
    }
    // Any still-undone defs indicate a cycle; skip them (not our bug class).
    for (uint32_t v = 0; v < defs.size(); v++) {
        if (!done[v]) {
            cout << "ERROR c o [check_synth_funs_sat] skipping var " << (v+1) << " (cyclic dep)" << endl;
            exit(-1);
        }
    }

    // Build ¬F(x, y_hat): substitute defined orig vars by y_hat in each clause,
    // add a per-clause indicator, and assert at least one substituted clause is unsat.
    vector<Lit> cl_indics;
    for (const auto& cl_orig : orig_clauses) {
        // Substitute defined orig vars with their y_hat.
        vector<Lit> cl_sub;
        cl_sub.reserve(cl_orig.size());
        for (const auto& l : cl_orig) {
            if (l.var() < defs.size() && defs[l.var()] != nullptr
                && y_hat[l.var()] != lit_Undef) {
                cl_sub.push_back(y_hat[l.var()] ^ l.sign());
            } else {
                cl_sub.push_back(l);
            }
        }
        // Add indicator: cl_ind → clause, i.e., (~cl_ind ∨ lits...)
        check.new_var();
        Lit cl_ind(check.nVars() - 1, false);
        vector<Lit> clause_with_ind;
        clause_with_ind.reserve(cl_sub.size() + 1);
        clause_with_ind.push_back(~cl_ind);
        for (const auto& l : cl_sub) clause_with_ind.push_back(l);
        check.add_clause(clause_with_ind);
        // Also: (¬l ∨ cl_ind) for each l, encoding cl_ind ↔ clause satisfied.
        for (const auto& l : cl_sub) {
            check.add_clause({cl_ind, ~l});
        }
        cl_indics.push_back(cl_ind);
    }
    // At least one indicator is false (i.e., corresponding substituted clause UNSAT).
    vector<Lit> at_least_one_unsat;
    for (const auto& ind : cl_indics) at_least_one_unsat.push_back(~ind);
    check.add_clause(at_least_one_unsat);

    auto ret = check.solve();
    if (ret == l_True) {
        cout << "c o [check_synth_funs_sat] DEFS SEMANTICALLY WRONG (F ∧ ¬F[y←y_hat] SAT)" << endl;
        const auto& model = check.get_model();
        cout << "c o [check_synth_funs_sat]   input sampl vars:";
        for (uint32_t sv : orig_sampl_vars) {
            cout << " x" << (sv+1) << "=" << (model[sv] == l_True ? 1 : 0);
        }
        cout << endl;
        // Find the first clause that's UNSAT under substitution.
        for (size_t i = 0; i < cl_indics.size() && i < orig_clauses.size(); i++) {
            if (model[cl_indics[i].var()] == l_False) {
                cout << "c o [check_synth_funs_sat]   first broken orig clause idx=" << i
                     << " cl=";
                for (const auto& l : orig_clauses[i]) {
                    cout << (l.sign() ? "-" : "") << (l.var()+1) << " ";
                }
                cout << endl;
                // Print each lit in clause and its substituted value under y_hat.
                for (const auto& l : orig_clauses[i]) {
                    uint32_t vv = l.var();
                    bool sub_val;
                    if (vv < defs.size() && defs[vv] != nullptr && y_hat[vv] != lit_Undef) {
                        bool yv = model[y_hat[vv].var()] == l_True;
                        sub_val = l.sign() ? !yv : yv;
                        cout << "c o [check_synth_funs_sat]     x" << (vv+1)
                             << " (defined, y_hat=" << (yv?1:0) << ", lit_val=" << (sub_val?1:0) << ")" << endl;
                    } else {
                        bool xv = model[vv] == l_True;
                        sub_val = l.sign() ? !xv : xv;
                        cout << "c o [check_synth_funs_sat]     x" << (vv+1)
                             << " (free, val=" << (xv?1:0) << ", lit_val=" << (sub_val?1:0) << ")" << endl;
                    }
                }
                break;
            }
        }
        return 0; // signal failure (don't know exact var)
    }
    return -1;
}

DLL_PUBLIC vector<lbool> SimplifiedCNF::get_2qbf_cex() const {
    assert(need_aig && all_ys_defined());
    const OrigTranslation trans(*this);
    const CoverProblem problem = trans.problem(*this);
    MetaSolver s;
    s.new_vars(problem.size());

    vector<uint32_t> ys;
    vector<aig_lit> roots;
    for (uint32_t v = 0; v < problem.size(); v++) if (problem.defined(v) && !problem.is_x[v]) {
        ys.push_back(v);
        roots.push_back(problem.def[v]);
    }
    AIGToCNF<MetaSolver> enc(s);
    const auto outs = enc.encode_batch(roots);
    for (size_t i = 0; i < ys.size(); i++) {
        const Lit y(ys[i], false);
        s.add_clause({~y, outs[i]});
        s.add_clause({y, ~outs[i]});
    }

    vector<Lit> some_false;
    for (const auto& cl : clauses) {
        s.new_var();
        const Lit f(s.nVars()-1, false);
        for (const auto& l : cl) s.add_clause({~f, ~l});
        some_false.push_back(f);
    }
    s.add_clause(some_false);

    const auto ret = s.solve();
    release_assert(ret != l_Undef);
    if (ret != l_True) return {};
    return trans.x_to_orig(*this, s.get_model());
}

DLL_PUBLIC bool SimplifiedCNF::is_2qbf_cex(const vector<lbool>& cex) const {
    MetaSolver s;
    s.new_vars(defs.size());
    for (const auto& cl : orig_clauses) s.add_clause(cl);
    vector<Lit> assumps;
    for (const auto& v : orig_sampl_vars) assumps.emplace_back(v, cex[v] != l_True);
    return s.solve(&assumps) == l_False;
}

DLL_PUBLIC vector<vector<Lit>> SimplifiedCNF::to_orig_cls(const vector<vector<Lit>>& cls) const {
    vector<Lit> to_orig(nVars(), lit_Undef);
    for (const auto& [orig, l] : orig_to_new_var) {
        if (to_orig[l.var()] != lit_Undef && !orig_sampl_vars.count(orig)) continue;
        to_orig[l.var()] = Lit(orig, l.sign());
    }
    vector<vector<Lit>> ret;
    for (const auto& cl : cls) {
        ret.emplace_back();
        for (const auto& l : cl) {
            release_assert(to_orig[l.var()] != lit_Undef);
            ret.back().push_back(to_orig[l.var()] ^ l.sign());
        }
    }
    return ret;
}

DLL_PUBLIC vector<lbool> SimplifiedCNF::get_2qbf_def_cex() const {
    for (const auto& v : orig_sampl_vars) {
        if (defs[v] == nullptr) continue;
        vector<lbool> cex(defs.size(), l_Undef);
        for (const auto& u : orig_sampl_vars) if (u != v) cex[u] = l_False;
        std::map<aig_lit, lbool> cache;
        const lbool val = AIG::evaluate(cex, defs[v], defs, cache);
        release_assert(val != l_Undef && "a def of an orig sampl var must be over orig sampl vars");
        cex[v] = val ^ true;
        SLOW_DEBUG_DO(assert(is_2qbf_cex(cex)));
        return cex;
    }
    SLOW_DEBUG_DO({
        auto mult = fg->one();
        auto two = fg->one();
        *two += *fg->one();
        for (const auto& v : orig_sampl_vars) if (!orig_to_new_var.count(v)) *mult *= *two;
        assert(*mult == *multiplier_weight && "an orig sampl var gone with no def must be free");
    });
    return {};
}

DLL_PUBLIC SimplifiedCNF SimplifiedCNF::get_cnf(
        unique_ptr<CMSat::SATSolver>& solver,
        const vector<uint32_t>& new_sampl_vars,
        const vector<uint32_t>& empty_sampl_vars,
        uint32_t verb
) const {
    SLOW_DEBUG_DO(assert(defs_invariant()));

    SimplifiedCNF scnf(fg);
    vector<CMSat::Lit> clause;
    bool is_xor, rhs;
    scnf.weighted = weighted;
    scnf.proj = get_projected();
    scnf.new_vars(solver->simplified_nvars());
    scnf.aig_mng = aig_mng;
    scnf.need_aig = need_aig;
    if (need_aig) {
        scnf.defs = defs;
        scnf.aig_mng = aig_mng;
        scnf.set_orig_sampl_vars(orig_sampl_vars);
        scnf.set_orig_clauses(orig_clauses);
    }

    if (verb >= 5) {
        for(const auto& v: new_sampl_vars)
            cout << "c o [w-debug] get_cnf sampl var: " << v+1 << endl;
        for(const auto& v: opt_sampl_vars)
            cout << "c o [w-debug] get_cnf opt sampl var: " << v+1 << endl;
        for(const auto& v: empty_sampl_vars)
            cout << "c o [w-debug] get_cnf empty sampl var: " << v+1 << endl;
    }

    {// We need to fix weights here via cnf2
        auto cnf2(*this);
        cnf2.fix_weights(solver, new_sampl_vars, empty_sampl_vars);
        solver->start_getting_constraints(false, true);
        if (cnf2.weighted) {
            map<CMSat::Lit, unique_ptr<CMSat::Field>> outer_w;
            for(const auto& [v, w]: cnf2.weights) {
                const CMSat::Lit l(v, false);
                outer_w[l] = w.pos->dup();
                outer_w[~l] = w.neg->dup();
                if (verb >= 5) {
                    cout << "c o [w-debug] outer_w " << l << " w: " << *w.pos << endl;
                    cout << "c o [w-debug] outer_w " << ~l << " w: " << *w.neg << endl;
                }
            }

            const auto trans = solver->get_weight_translation();
            map<CMSat::Lit, unique_ptr<CMSat::Field>> inter_w;
            for(const auto& w: outer_w) {
                CMSat::Lit orig = w.first;
                CMSat::Lit t = trans[orig.toInt()];
                inter_w[t] = w.second->dup();
            }

            for(const auto& myw: inter_w) {
                if (myw.first.var() >= scnf.nvars) continue;
                if (verb >= 5)
                    cout << " c o [w-debug] int w: " << myw.first << " " << *myw.second << endl;
                scnf.set_lit_weight(myw.first, myw.second);
            }
        }
        *scnf.multiplier_weight = *cnf2.multiplier_weight;

        // Map orig set to new set
        scnf.set_sampl_vars(solver->translate_sampl_set(cnf2.sampl_vars));
        scnf.set_opt_sampl_vars(solver->translate_sampl_set(cnf2.opt_sampl_vars));
        sort(scnf.sampl_vars.begin(), scnf.sampl_vars.end());
        sort(scnf.opt_sampl_vars.begin(), scnf.opt_sampl_vars.end());
    }

    // Get clauses
    while(solver->get_next_constraint(clause, is_xor, rhs)) {
        assert(!is_xor); assert(rhs);
        scnf.clauses.push_back(clause);
    }

    // Get fixed and BVE AIG mapping
    if (need_aig) {
        get_fixed_values(scnf, solver);
        get_bve_mapping(scnf, solver, verb);
    }
    solver->end_getting_constraints();

    // RED clauses
    solver->start_getting_constraints(true, true);
    while(solver->get_next_constraint(clause, is_xor, rhs)) {
        assert(!is_xor); assert(rhs);
        scnf.red_clauses.push_back(clause);
    }
    solver->end_getting_constraints();


    if (verb >= 5) {
        cout << "w-debug AFTER PURA FINAL sampl_vars    : ";
        for(const auto& v: scnf.sampl_vars) {
            cout << v+1 << " ";
        }
        cout << endl;
        cout << "w-debug AFTER PURA FINAL opt_sampl_vars: ";
        for(const auto& v: scnf.opt_sampl_vars) cout << v+1 << " ";
        cout << endl;
    }

    // Now we do the mapping. Otherwise, above will be complicated
    // This ALSO gets all the fixed values
    scnf.orig_to_new_var = solver->update_var_mapping(orig_to_new_var);
    scnf.restore_no_touch(solver, *this);
    fix_mapping_after_renumber(scnf, verb);
    if (verb) cout << "c o solver orig num vars: " << solver->nVars() << " solver simp num vars: "
        << solver->simplified_nvars() << endl;

    SLOW_DEBUG_DO(assert(scnf.defs_invariant()));
    return scnf;
}

// a protected var dies with the var it was replaced with
static void expand_with_eq_classes(set<uint32_t>& vars, CMSat::SATSolver* solver) {
    if (vars.empty()) return;
    const auto eq = solver->get_all_binary_xors();
    bool changed = true;
    while(changed) {
        changed = false;
        for(const auto& p: eq) {
            const bool a = vars.count(p.first.var());
            const bool b = vars.count(p.second.var());
            if (a == b) continue;
            vars.insert(a ? p.second.var() : p.first.var());
            changed = true;
        }
    }
}

DLL_PUBLIC void ArjunNS::clean_sampl_get_empties_prot(CMSat::SATSolver* solver,
        vector<uint32_t>& sampl_vars, vector<uint32_t>& empty_vars, set<uint32_t> prot) {
    if (prot.empty()) { solver->clean_sampl_get_empties(sampl_vars, empty_vars); return; }
    expand_with_eq_classes(prot, solver);
    vector<uint32_t> held;
    std::erase_if(sampl_vars, [&](uint32_t v) {
            if (!prot.count(v)) return false;
            held.push_back(v);
            return true; });
    solver->clean_sampl_get_empties(sampl_vars, empty_vars);
    sampl_vars.insert(sampl_vars.end(), held.begin(), held.end());
    std::sort(sampl_vars.begin(), sampl_vars.end());
}

DLL_PUBLIC void SimplifiedCNF::set_no_touch_vars(const vector<uint32_t>& vars) {
    if (vars.empty()) return;
    set<uint32_t> s(vars.begin(), vars.end());
    if (*s.begin() != 0 || *s.rbegin() != s.size()-1) {
        cout << "ERROR: 'c p no-touch' must be the consecutive prefix 1..k of the variables"
            << endl;
        exit(-1);
    }
    n_no_touch = s.size();
}

DLL_PUBLIC void SimplifiedCNF::check_no_touch_sanity() const {
    if (n_no_touch == 0) return;
    if (n_no_touch > nvars) {
        cout << "ERROR: 'c p no-touch' has " << n_no_touch << " variables, but the CNF only has "
            << nvars << endl;
        exit(-1);
    }
    set<uint32_t> sampl(sampl_vars.begin(), sampl_vars.end());
    for(uint32_t v = 0; v < n_no_touch; v++) {
        if (!sampl.count(v)) {
            cout << "ERROR: variable " << v+1 << " is in 'c p no-touch' but not in 'c p show'."
                << " Every no-touch variable must be in the sampling set." << endl;
            exit(-1);
        }
    }
}

DLL_PUBLIC void SimplifiedCNF::check_no_touch_mapping() const {
    if (n_no_touch == 0) return;
    const set<uint32_t> sampl(sampl_vars.begin(), sampl_vars.end());
    set<uint32_t> seen;
    for(uint32_t v = 0; v < n_no_touch; v++) {
        const auto it = orig_to_new_var.find(v);
        if (it == orig_to_new_var.end()) {
            cout << "ERROR: no-touch var " << v+1 << " no longer maps into the CNF" << endl;
            exit(-1);
        }
        const CMSat::Lit l = it->second;
        if (l.sign()) {
            cout << "ERROR: no-touch var " << v+1 << " maps to negated literal " << l << endl;
            exit(-1);
        }
        if (l.var() >= nvars) {
            cout << "ERROR: no-touch var " << v+1 << " maps to var " << l.var()+1
                << " but the CNF only has " << nvars << endl;
            exit(-1);
        }
        if (!seen.insert(l.var()).second) {
            cout << "ERROR: two no-touch vars both map to CNF var " << l.var()+1 << endl;
            exit(-1);
        }
        if (!sampl.count(l.var())) {
            cout << "ERROR: no-touch var " << v+1 << " (CNF var " << l.var()+1
                << ") fell out of the sampling set" << endl;
            exit(-1);
        }
    }
}

// CMS loses a no-touch var by fixing it, or by collapsing it into another
// no-touch var. Re-create it and tie it back.
DLL_PUBLIC void SimplifiedCNF::restore_no_touch(unique_ptr<CMSat::SATSolver>& solver,
        const SimplifiedCNF& prev) {
    n_no_touch = prev.n_no_touch;
    if (n_no_touch == 0) return;
    release_assert(!need_aig && "no-touch is not supported together with synthesis");

    map<uint32_t, bool> fixed;
    for(const auto& l: solver->get_zero_assigned_lits())
        if (l.var() < prev.nVars()) fixed[l.var()] = !l.sign();

    set<uint32_t> claimed;
    set<uint32_t> sampl(sampl_vars.begin(), sampl_vars.end());
    set<uint32_t> opt_sampl(opt_sampl_vars.begin(), opt_sampl_vars.end());
    for(uint32_t v = 0; v < n_no_touch; v++) {
        const auto it = orig_to_new_var.find(v);
        // a signed mapping means the var now stands for its NEGATION
        if (it != orig_to_new_var.end() && !it->second.sign()
                && !claimed.count(it->second.var())) {
            claimed.insert(it->second.var());
            sampl.insert(it->second.var());
            opt_sampl.insert(it->second.var());
            continue;
        }

        const uint32_t x = nvars;
        nvars++;
        defs.push_back(aig_lit());
        if (it != orig_to_new_var.end()) {
            const CMSat::Lit rep = it->second;
            add_clause({CMSat::Lit(x, true), rep});
            add_clause({CMSat::Lit(x, false), ~rep});
        } else {
            const auto p = prev.orig_to_new_var.find(v);
            release_assert(p != prev.orig_to_new_var.end() && "no-touch var was already lost");
            const auto f = fixed.find(p->second.var());
            // on UNSAT there is an empty clause, values are meaningless
            release_assert((f != fixed.end() || !solver->okay()) &&
                    "no-touch var vanished but was not fixed");
            if (f != fixed.end()) add_clause({CMSat::Lit(x, !(f->second ^ p->second.sign()))});
        }
        orig_to_new_var[v] = CMSat::Lit(x, false);
        claimed.insert(x);
        sampl.insert(x);
        opt_sampl.insert(x);
    }
    set_sampl_vars(sampl, true);
    set_opt_sampl_vars(opt_sampl);
}

DLL_PUBLIC void SimplifiedCNF::fix_mapping_after_renumber(SimplifiedCNF& scnf, const uint32_t verb) const {
    if (verb >= 1)
        cout << "c o [get-cnf] Checking for variables mapping to same new var to set AIG definitions..." << endl;
    map<uint32_t, vector<uint32_t>> new_var_to_origs;
    for(const auto& it: scnf.orig_to_new_var) {
        const auto& orig = it.first;
        const auto& n = it.second;
        new_var_to_origs[n.var()].push_back(orig);
    }

    for(const auto& it: new_var_to_origs) {
        const auto& origs = it.second;
        if (origs.size() <= 1) continue;

        if (verb >= 3) {
            cout << "c o [get-cnf] Found " << origs.size()
                << " original vars mapping to new var " << CMSat::Lit(it.first, false) << ": ";
            for(const auto& o: origs) cout << CMSat::Lit(o, false) << " ";
            cout << endl;
        }

        // Find which orig to keep undefined (prefer no-touch, then orig_sampl_vars)
        uint32_t orig_to_keep = UINT32_MAX;
        for(const auto& o: origs) {
            if (o < scnf.n_no_touch) { orig_to_keep = o; break; }
        }
        if (orig_to_keep == UINT32_MAX) for(const auto& o: origs) {
            if (scnf.orig_sampl_vars.count(o)) {
                orig_to_keep = o;
                break;
            }
        }
        if (orig_to_keep == UINT32_MAX) orig_to_keep = origs[0];

        if (verb >= 3)
            cout << "c o [get-cnf] Keeping orig var " << CMSat::Lit(orig_to_keep, false)
                << " undefined, defining others by it." << endl;

        for(const auto& o: origs) {
            if (o ==  orig_to_keep) continue;
            const CMSat::Lit n = scnf.orig_to_new_var.at(o);
            const CMSat::Lit n_keep = scnf.orig_to_new_var.at(orig_to_keep);
            scnf.orig_to_new_var.erase(o);
            if (need_aig) {
                assert(scnf.defs[o] == nullptr);
                scnf.defs[o] = AIG::new_lit(CMSat::Lit(orig_to_keep, n.sign() ^ n_keep.sign()));
                if (verb >= 3) cout << "c o [get-cnf] set aig for var: " << CMSat::Lit(o, false)
                    << " to that of " << CMSat::Lit(orig_to_keep, false)
                    << " since both map to the same new var " << n << endl;
            }
        }
    }
}

// Deserialize SimplifiedCNF from binary file
DLL_PUBLIC void SimplifiedCNF::read_aig_defs(ifstream& in) {
    // Read simple fields
    in.read((char*)&nvars, sizeof(nvars));
    in.read((char*)&backbone_done, sizeof(backbone_done));
    in.read((char*)&proj, sizeof(proj));
    in.read((char*)&need_aig, sizeof(need_aig));
    in.read((char*)&after_backward_round_synth, sizeof(after_backward_round_synth));
    in.read((char*)&weighted, sizeof(weighted));
    in.read((char*)&sampl_vars_set, sizeof(sampl_vars_set));
    in.read((char*)&opt_sampl_vars_set, sizeof(opt_sampl_vars_set));
    in.read((char*)&orig_sampl_vars_set, sizeof(orig_sampl_vars_set));

    // Read sampl_vars
    uint32_t sz;
    in.read((char*)&sz, sizeof(sz));
    sampl_vars.resize(sz);
    in.read((char*)sampl_vars.data(), sz * sizeof(uint32_t));

    // Read opt_sampl_vars
    in.read((char*)&sz, sizeof(sz));
    opt_sampl_vars.resize(sz);
    in.read((char*)opt_sampl_vars.data(), sz * sizeof(uint32_t));

    // Read orig_sampl_vars
    in.read((char*)&sz, sizeof(sz));
    vector<uint32_t> orig_sampl_vars_v(sz);
    in.read((char*)orig_sampl_vars_v.data(), sz * sizeof(uint32_t));
    orig_sampl_vars.clear();
    orig_sampl_vars.insert(orig_sampl_vars_v.begin(), orig_sampl_vars_v.end());

    // Read clauses
    in.read((char*)&sz, sizeof(sz));
    clauses.resize(sz);
    for (uint32_t i = 0; i < sz; i++) {
        uint32_t cl_sz;
        in.read((char*)&cl_sz, sizeof(cl_sz));
        clauses[i].resize(cl_sz);
        for (uint32_t j = 0; j < cl_sz; j++) {
            uint32_t v;
            bool sign;
            in.read((char*)&v, sizeof(v));
            in.read((char*)&sign, sizeof(sign));
            clauses[i][j] = CMSat::Lit(v, sign);
        }
    }

    // Read orig_clauses
    in.read((char*)&sz, sizeof(sz));
    orig_clauses.resize(sz);
    for (uint32_t i = 0; i < sz; i++) {
        uint32_t cl_sz;
        in.read((char*)&cl_sz, sizeof(cl_sz));
        orig_clauses[i].resize(cl_sz);
        for (uint32_t j = 0; j < cl_sz; j++) {
            uint32_t v;
            bool sign;
            in.read((char*)&v, sizeof(v));
            in.read((char*)&sign, sizeof(sign));
            orig_clauses[i][j] = CMSat::Lit(v, sign);
        }
    }

    // Read orig_to_new_var
    in.read((char*)&sz, sizeof(sz));
    orig_to_new_var.clear();
    for (uint32_t i = 0; i < sz; i++) {
        uint32_t orig, lit_var;
        bool lit_sign;
        in.read((char*)&orig, sizeof(orig));
        in.read((char*)&lit_var, sizeof(lit_var));
        in.read((char*)&lit_sign, sizeof(lit_sign));
        orig_to_new_var[orig] = CMSat::Lit(lit_var, lit_sign);
    }

    // Read AIGs
    uint32_t num_nodes;
    in.read((char*)&num_nodes, sizeof(num_nodes));
    cout << "c o [aig-io] Reading " << num_nodes << " AIG nodes from file." << endl;

    // AND nodes stored as (type, var, l_id, l_neg, r_id, r_neg); leaves as
    // (type, var) only, their sign living on the referring edge (def block below).
    vector<aig_node_ptr> id_to_node(num_nodes, nullptr);
    for (uint32_t i = 0; i < num_nodes; i++) {
        auto node = make_shared<AIG>();
        uint32_t id;
        in.read((char*)&id, sizeof(id));
        in.read((char*)&node->type, sizeof(node->type));
        in.read((char*)&node->var, sizeof(node->var));
        if (node->type == AIGT::t_and) {
            uint32_t lid, rid;
            bool lneg, rneg;
            in.read((char*)&lid, sizeof(lid));
            in.read((char*)&lneg, sizeof(lneg));
            in.read((char*)&rid, sizeof(rid));
            in.read((char*)&rneg, sizeof(rneg));
            assert(id_to_node[lid] != nullptr);
            assert(id_to_node[rid] != nullptr);
            node->l = aig_lit(id_to_node[lid], lneg);
            node->r = aig_lit(id_to_node[rid], rneg);
        }
        assert(id < num_nodes);
        id_to_node[id] = node;
    }

    // Read defs map. Each def is a signed edge: (node id, edge neg).
    uint32_t num_defs;
    in.read((char*)&num_defs, sizeof(num_defs));
    cout << "c o [aig-io] Reading " << num_defs << " AIG defs from file." << endl;
    defs.clear();
    defs.resize(num_defs);
    for (uint32_t i = 0; i < num_defs; i++) {
        uint32_t id;
        in.read((char*)&id, sizeof(id));
        if (id == UINT32_MAX) {
            defs[i] = aig_lit();
            continue;
        }
        bool edge_neg;
        in.read((char*)&edge_neg, sizeof(edge_neg));
        assert(id < num_nodes);
        assert(id_to_node[id] != nullptr);
        defs[i] = aig_lit(id_to_node[id], edge_neg);
    }
}

// Serialize SimplifiedCNF to binary file
DLL_PUBLIC void SimplifiedCNF::write_aig_defs(ofstream& out) const {
    // Write simple fields
    out.write((char*)&nvars, sizeof(nvars));
    out.write((char*)&backbone_done, sizeof(backbone_done));
    out.write((char*)&proj, sizeof(proj));
    out.write((char*)&need_aig, sizeof(need_aig));
    out.write((char*)&after_backward_round_synth, sizeof(after_backward_round_synth));
    out.write((char*)&weighted, sizeof(weighted));
    out.write((char*)&sampl_vars_set, sizeof(sampl_vars_set));
    out.write((char*)&opt_sampl_vars_set, sizeof(opt_sampl_vars_set));
    out.write((char*)&orig_sampl_vars_set, sizeof(orig_sampl_vars_set));

    // Write sampl_vars
    uint32_t sz = sampl_vars.size();
    out.write((char*)&sz, sizeof(sz));
    out.write((char*)sampl_vars.data(), sz * sizeof(uint32_t));

    // Write opt_sampl_vars
    sz = opt_sampl_vars.size();
    out.write((char*)&sz, sizeof(sz));
    out.write((char*)opt_sampl_vars.data(), sz * sizeof(uint32_t));

    // Write orig_sampl_vars
    sz = orig_sampl_vars.size();
    out.write((char*)&sz, sizeof(sz));
    for(const auto& v : orig_sampl_vars) out.write((char*)&v, sizeof(v));

    // Write clauses
    sz = clauses.size();
    out.write((char*)&sz, sizeof(sz));
    for (const auto& cl : clauses) {
        uint32_t cl_sz = cl.size();
        out.write((char*)&cl_sz, sizeof(cl_sz));
        for (const auto& lit : cl) {
            uint32_t v = lit.var();
            bool sign = lit.sign();
            out.write((char*)&v, sizeof(v));
            out.write((char*)&sign, sizeof(sign));
        }
    }

    // Write orig_clauses
    sz = orig_clauses.size();
    out.write((char*)&sz, sizeof(sz));
    for (const auto& cl : orig_clauses) {
        uint32_t cl_sz = cl.size();
        out.write((char*)&cl_sz, sizeof(cl_sz));
        for (const auto& lit : cl) {
            uint32_t v = lit.var();
            bool sign = lit.sign();
            out.write((char*)&v, sizeof(v));
            out.write((char*)&sign, sizeof(sign));
        }
    }

    // Write orig_to_new_var
    sz = orig_to_new_var.size();
    out.write((char*)&sz, sizeof(sz));
    for (const auto& [orig, n] : orig_to_new_var) {
        out.write((char*)&orig, sizeof(orig));
        uint32_t lit_var = n.var();
        bool lit_sign = n.sign();
        out.write((char*)&lit_var, sizeof(lit_var));
        out.write((char*)&lit_sign, sizeof(lit_sign));
    }

    // 1. Collect all unique AIG nodes by traversing the DAG
    map<AIG*, uint32_t> node_to_id;
    map<uint32_t, AIG*> id_to_node;
    uint32_t next_id = 0;
    vector<uint32_t> order;

    // Iterative (deep AIGs overflow the stack): ids in preorder, `order` in postorder
    vector<std::pair<AIG*, uint8_t>> st;
    auto visit = [&](AIG* a) {
        if (!a || node_to_id.count(a)) return;
        const uint32_t id = next_id++;
        node_to_id[a] = id;
        id_to_node[id] = a;
        st.push_back({a, 0});
    };
    for (const auto& aig : defs) {
        visit(aig.get());
        while (!st.empty()) {
            auto& [a, done] = st.back();
            if (a->type == AIGT::t_and && done < 2) {
                AIG* c = (done++ == 0) ? a->l.get() : a->r.get();
                visit(c);
                continue;
            }
            order.push_back(node_to_id[a]);
            st.pop_back();
        }
    }

    // 2. Write number of nodes
    uint32_t num_nodes = id_to_node.size();
    uint32_t num_ands = 0;
    for (const auto& [id, a] : id_to_node) num_ands += a->type == AIGT::t_and;
    cout << "c o [aig-io] Writing " << num_nodes << " AIG nodes (" << num_ands << " AND) to file." << endl;
    out.write((char*)&num_nodes, sizeof(num_nodes));

    // 3. Write each node postorder (children first). AND nodes carry their two
    //    signed child edges; leaf sign moves to the referring edge (defs block below).
    for (auto id : order) {
        AIG* node = id_to_node[id];
        out.write((char*)&id, sizeof(id));
        out.write((char*)&node->type, sizeof(node->type));
        out.write((char*)&node->var, sizeof(node->var));
        if (node->type == AIGT::t_and) {
            uint32_t lid = node_to_id[node->l.get()];
            uint32_t rid = node_to_id[node->r.get()];
            bool lneg = node->l.neg;
            bool rneg = node->r.neg;
            out.write((char*)&lid, sizeof(lid));
            out.write((char*)&lneg, sizeof(lneg));
            out.write((char*)&rid, sizeof(rid));
            out.write((char*)&rneg, sizeof(rneg));
        }
    }

    // 4. Write defs map. Each def is a signed root edge (node id + edge neg).
    uint32_t num_defs = defs.size();
    out.write((char*)&num_defs, sizeof(num_defs));
    cout << "c o [aig-io] Writing " << num_defs << " AIG defs to file." << endl;
    for (const auto& aig : defs) {
        if (aig == nullptr) {
            uint32_t id = UINT32_MAX;
            out.write((char*)&id, sizeof(id));
            continue;
        }
        uint32_t id = node_to_id[aig.get()];
        bool edge_neg = aig.neg;
        out.write((char*)&id, sizeof(id));
        out.write((char*)&edge_neg, sizeof(edge_neg));
    }
}

DLL_PUBLIC void SimplifiedCNF::write_aig_defs_to_file(const string& fname) const {
    ofstream out(fname, std::ios::binary);
    if (!out) {
        cerr << "ERROR: Cannot open file for writing: " << fname << endl;
        exit(EXIT_FAILURE);
    }
    write_aig_defs(out);
    out.close();
    cout << "c o Wrote AIG defs: " << fname << endl;
}


DLL_PUBLIC void SimplifiedCNF::write_aig_defs_to_file_txt(const string& fname) const {
    ofstream out(fname);
    if (!out) {
        cerr << "ERROR: Cannot open file for writing: " << fname << endl;
        exit(EXIT_FAILURE);
    }
    for(uint32_t i = 0; i < defs.size(); i++) {
        auto def = defs[i];
        out << "var " << i+1 << ": ";
        if (def == nullptr) {
            out << "input\n";
        } else {
            out << def << "\n";
        }
    }
    out.close();
    cout << "c o Wrote TXT AIG defs: " << fname << endl;
}

DLL_PUBLIC void SimplifiedCNF::write_aig_def_to_verilog(const string& fname) const {
    SLOW_DEBUG_DO(assert(get_need_aig() && defs_invariant()));

    ofstream fout(fname);
    if (!fout) {
        cerr << "ERROR: Cannot open file for writing: " << fname << endl;
        exit(EXIT_FAILURE);
    }
    write_verilog(fout, defs, orig_sampl_vars);
    fout.close();
    cout << "c o Wrote Verilog AIG: " << fname << endl;
}

DLL_PUBLIC void SimplifiedCNF::write_sample_defs(const string& fname) const {
    assert(get_need_aig());
    ofstream out(fname);
    if (!out) {
        cerr << "ERROR: Cannot open file for writing: " << fname << endl;
        exit(EXIT_FAILURE);
    }
    vector<char> constrained(defs.size(), 0);
    for(const auto& cl: orig_clauses) for(const auto& l: cl) constrained[l.var()] = 1;

    out << "p defs " << defs.size() << " " << nVars() << "\n";
    vector<char> var_done(defs.size(), 0);
    for(uint32_t v = 0; v < defs.size(); v++) {
        const auto it = orig_to_new_var.find(v);
        if (it != orig_to_new_var.end()) out << "n " << v+1 << " " << it->second << "\n";
        else if (defs[v] == nullptr) {
            const bool free = orig_sampl_vars.count(v) || !constrained[v];
            out << (free ? "f " : "u ") << v+1 << "\n";
        } else continue;
        var_done[v] = 1;
    }

    // Iterative: deep AIGs overflow the stack
    std::unordered_map<uint64_t, int64_t> node_to_lit;
    int64_t next_id = defs.size()+1;
    struct Todo { const AIG* node; uint32_t var; };
    vector<Todo> todo;
    auto lit_of = [&](const aig_lit& a) {
        const int64_t l = node_to_lit.at(a->nid);
        return a.neg ? -l : l;
    };
    for(uint32_t root = 0; root < defs.size(); root++) {
        if (var_done[root]) continue;
        todo.push_back({nullptr, root});
        while(!todo.empty()) {
            const auto [node, var] = todo.back();
            if (node == nullptr) {
                if (var_done[var]) { todo.pop_back(); continue; }
                const auto& def = defs[var];
                if (!node_to_lit.count(def->nid)) { todo.push_back({def.get(), 0}); continue; }
                out << "d " << var+1 << " " << lit_of(def) << "\n";
                var_done[var] = 1;
            } else if (!node_to_lit.count(node->nid)) {
                if (node->type == AIGT::t_lit) {
                    if (!var_done[node->var]) { todo.push_back({nullptr, node->var}); continue; }
                    node_to_lit[node->nid] = (int64_t)node->var+1;
                } else if (node->type == AIGT::t_const) {
                    out << "t " << next_id << "\n";
                    node_to_lit[node->nid] = next_id++;
                } else {
                    const bool need_l = !node_to_lit.count(node->l->nid);
                    const bool need_r = !node_to_lit.count(node->r->nid);
                    if (need_r) todo.push_back({node->r.get(), 0});
                    if (need_l) todo.push_back({node->l.get(), 0});
                    if (need_l || need_r) continue;
                    out << "a " << next_id << " " << lit_of(node->l) << " " << lit_of(node->r) << "\n";
                    node_to_lit[node->nid] = next_id++;
                }
            }
            todo.pop_back();
        }
    }
    out.close();
    cout << "c o Wrote sample definitions: " << fname << endl;
}

// Only the functions and their inputs are in the file: there is no CNF
DLL_PUBLIC void SimplifiedCNF::read_aig_defs_from_verilog(const string& fname) {
    ifstream in(fname);
    if (!in) {
        cerr << "ERROR: Cannot open file for reading: " << fname << endl;
        exit(EXIT_FAILURE);
    }
    *this = SimplifiedCNF(fg);
    string err;
    if (!read_verilog(in, defs, orig_sampl_vars, err)) {
        cerr << "ERROR: " << fname << ": " << err << endl;
        exit(EXIT_FAILURE);
    }
    need_aig = true;
    orig_sampl_vars_set = true;
    sampl_vars_set = true;
    opt_sampl_vars_set = true;
    cout << "c o Read Verilog AIG: " << fname << endl;
}

// Read AIG defs from file (opens file for you)
DLL_PUBLIC void SimplifiedCNF::read_aig_defs_from_file(const string& fname) {
    ifstream in(fname, std::ios::binary);
    if (!in) {
        cerr << "ERROR: Cannot open file for reading: " << fname << endl;
        exit(EXIT_FAILURE);
    }
    read_aig_defs(in);
    in.close();
}

// *this is the processed CNF, "s" the original. *this may have more defs than
// the original CNF, since BVA can add vars.
DLL_PUBLIC vector<CMSat::lbool> SimplifiedCNF::extend_sample(const vector<CMSat::lbool>& s, const bool relaxed) const {
    SLOW_DEBUG_DO(assert(get_need_aig() && defs_invariant()));
    assert(s.size() <= defs.size() && "Sample size must be at least the number of variables. BVA could add vars");
    assert(check_orig_sampl_vars_undefined());

    for(uint32_t v = 0; v < s.size(); v++) {
        if (orig_sampl_vars.count(v)) {
            assert(s[v] != CMSat::l_Undef && "Original sampling variable must be defined in the sample");
        } else {
            if (!relaxed) assert(defs[v] != nullptr && "Non-original sampling variable must have definition");
            assert(s[v] == CMSat::l_Undef && "Non-original sampling variable must be undefined in the sample");
        }
    }

    vector<lbool> vals(defs.size(), l_Undef);
    for(const auto& v: orig_sampl_vars) vals[v] = s[v];

    map<aig_lit, CMSat::lbool> cache;
    for(uint32_t v = 0; v < defs.size(); v++) {
        if (defs[v] == nullptr) continue;
        auto val = AIG::evaluate(s, defs[v], defs, cache);
        vals[v] = val;
    }
    return vals;
}

// Used after SBVA to replace clauses
DLL_PUBLIC void SimplifiedCNF::replace_clauses_with(vector<int>& ret, uint32_t new_nvars, uint32_t new_nclauses) {
    nvars = new_nvars;
    clauses.clear();
    vector<CMSat::Lit> cl;
    uint32_t at = 0;
    uint32_t num_parsed = 0;
    while(ret.size() > at) {
        int l = ret[at++];
        if (l == 0) {
            // NOTE: add_clause() drops tautologies (x v -x), and normalizes clauses
            add_clause(cl);
            cl.clear();
            num_parsed++;
            continue;
        }
        cl.emplace_back(abs(l)-1, l < 0);
    }
    assert(cl.empty() && "SBVA should have ended with a 0");
    assert(num_parsed == new_nclauses && "Number of clauses mismatch after SBVA");
}

// returns in CNF (new vars) the dependencies of each variable
// every LHS element in the map is a backward_defined variable
// input variables are NOT included in the dependencies
DLL_PUBLIC map<uint32_t, set<uint32_t>> SimplifiedCNF::compute_dependencies(const set<uint32_t>& vars) const {
    auto new_to_orig_var = get_new_to_orig_var();
    DepCache cache;
    map<uint32_t, set<uint32_t>> ret;
    for(const auto& n: vars) {
        const auto orig_v = new_to_orig_var.at(n).var();
        const auto& ret_orig = get_dependent_vars_recursive(orig_v, cache);
        set<uint32_t> ret_new;
        for(const auto& ov: ret_orig) {
            if(!orig_to_new_var.count(ov)) continue;
            if (orig_sampl_vars.count(ov)) continue; //orig sampl vars not included
            const CMSat::Lit nl = orig_to_new_var.at(ov);
            assert(nl != CMSat::lit_Undef);
            ret_new.insert(nl.var());
        }
        ret[n] = ret_new;
    }
    return ret;
}


DLL_PUBLIC void SimplifiedCNF::fix_weights(unique_ptr<CMSat::SATSolver>& solver,
        const vector<uint32_t>& new_sampl_vars,
        const vector<uint32_t>& empty_sampling_vars) {
    for(const auto& v: new_sampl_vars) check_var(v);
    for(const auto& v: empty_sampling_vars) check_var(v);
    set<uint32_t> sampling_vars_set(new_sampl_vars.begin(), new_sampl_vars.end());
    set<uint32_t> opt_sampling_vars_set(opt_sampl_vars.begin(), opt_sampl_vars.end());
    constexpr bool debug_w = false;
    if (debug_w)
        cout << __FUNCTION__ << " [w-debug] orig multiplier_weight: "
            << *multiplier_weight << endl;

    // Take units
    for(const auto& l: solver->get_zero_assigned_lits()) {
        if (l.var() >= nVars()) continue;
        if (debug_w)
            cout << __FUNCTION__ << " [w-debug] orig unit l: " << l
                << " w: " << *get_lit_weight(l) << endl;
        sampling_vars_set.erase(l.var());
        opt_sampling_vars_set.erase(l.var());
        if (get_weighted()) {
            *multiplier_weight *= *get_lit_weight(l);
            if (debug_w)
                cout << __FUNCTION__ << " [w-debug] unit: " << l
                    << " multiplier_weight: " << *multiplier_weight << endl;
            unset_var_weight(l.var());
        }
    }

    // Take bin XORs
    // [ replaced, replaced_with ]
    const auto eq_lits = solver->get_all_binary_xors();
    for(auto p: eq_lits) {
        if (p.first.var() >= nVars() || p.second.var() >= nVars()) continue;
        if (debug_w)
            cout << __FUNCTION__ << " [w-debug] repl: " << p.first
                << " with " << p.second << endl;
        if (get_weighted()) {
            auto wp2 = get_lit_weight(p.second);
            auto wn2 = get_lit_weight(~p.second);
            auto wp1 = get_lit_weight(p.first);
            auto wn1 = get_lit_weight(~p.first);
            if (debug_w) {
                cout << __FUNCTION__ << " [w-debug] wp1 " << *wp1
                    << " wn1 " << *wn1 << endl;
                cout << __FUNCTION__ << " [w-debug] wp2 " << *wp2
                    << " wn2 " << *wn2 << endl;
            }
            *wp2 *= *wp1;
            *wn2 *= *wn1;
            set_lit_weight(p.second, wp2);
            set_lit_weight(~p.second, wn2);
            if (debug_w) {
                cout << __FUNCTION__ << " [w-debug] set lit " << p.second
                    << " weight to " << *wp2 << endl;
                cout << __FUNCTION__ << " [w-debug] set lit " << ~p.second
                    << " weight to " << *wn2 << endl;
            }
            unset_var_weight(p.first.var());
        }
    }

    set_sampl_vars(sampling_vars_set, true);
    set_opt_sampl_vars(opt_sampling_vars_set);

    solver->start_getting_constraints(false);
    sampl_vars = solver->translate_sampl_set(new_sampl_vars);
    opt_sampl_vars = solver->translate_sampl_set(opt_sampl_vars);
    auto empty_sampling_vars2 = solver->translate_sampl_set(empty_sampling_vars);
    solver->end_getting_constraints();

    sampling_vars_set.clear();
    sampling_vars_set.insert(sampl_vars.begin(), sampl_vars.end());
    opt_sampling_vars_set.clear();
    opt_sampling_vars_set.insert(opt_sampl_vars.begin(), opt_sampl_vars.end());
    for(const auto& v: empty_sampling_vars2) {
        sampling_vars_set.erase(v);
        opt_sampling_vars_set.erase(v);

        if (debug_w)
            cout << __FUNCTION__ << " [w-debug] empty sampling var: " << v+1 << endl;
        auto tmp = fg->zero();
        if (get_weighted()) {
            CMSat::Lit l(v, false);
            *tmp += *get_lit_weight(l);
            *tmp += *get_lit_weight(~l);
            unset_var_weight(l.var());
        } else {
            *tmp = *fg->one();
            *tmp += *fg->one();
        }
        *multiplier_weight *= *tmp;
        if (debug_w)
            cout << __FUNCTION__ << " [w-debug] empty mul: " << *tmp
                << " final multiplier_weight: " << *multiplier_weight << endl;
    }

    set_sampl_vars(sampling_vars_set, true);
    set_opt_sampl_vars(opt_sampling_vars_set);

    for(uint32_t i = 0; i < nVars(); i++) {
        if (opt_sampling_vars_set.count(i) == 0) unset_var_weight(i);
    }

    if (debug_w) {
        cout << "w-debug FINAL sampl_vars    : ";
        for(const auto& v: sampl_vars) cout << v+1 << " ";
        cout << endl;
        cout << "w-debug FINAL opt_sampl_vars: ";
        for(const auto& v: opt_sampl_vars) {
            cout << v+1 << " ";
        }
        cout << endl;
    }
}

DLL_PUBLIC void SimplifiedCNF::renumber_sampling_vars_for_ganak() {
    // With need_aig, defs stay in the ORIG number space: only the map changes.
    assert(sampl_vars.size() <= opt_sampl_vars.size());
    // NOTE: we do not need to update defs, because defs is ORIG to ORIG

    // Create mapping
    constexpr uint32_t m = numeric_limits<uint32_t>::max();
    vector<uint32_t> map_here_to_there(nvars, m);
    uint32_t i = 0;
    check_no_touch_mapping();
    for(uint32_t v = 0; v < n_no_touch; v++) { // back to their original 0..k-1
        map_here_to_there[orig_to_new_var.at(v).var()] = i;
        i++;
    }
    for(const auto& v: sampl_vars) {
        assert(v < nvars);
        if (map_here_to_there[v] != m) continue;
        map_here_to_there[v] = i;
        i++;
    }
    for(const auto& v: opt_sampl_vars) {
        assert(v < nvars);
        if (map_here_to_there[v] == m) {
            map_here_to_there[v] = i;
            i++;
        }
    }
    for(uint32_t x = 0; x < nvars; x++) {
        if (map_here_to_there[x] == m) {
            map_here_to_there[x] = i;
            i++;
        }
    }
    assert(i == nvars);

    // Update var map
    map<uint32_t, CMSat::Lit> upd_vmap;
    for(const auto& [o,n]: orig_to_new_var) {
        if (n != CMSat::lit_Undef) {
            CMSat::Lit l = n;
            l = CMSat::Lit(map_here_to_there[l.var()], l.sign());
            upd_vmap[o] = l;
        } else {
            upd_vmap[o] = n;
        }
    }
    orig_to_new_var = upd_vmap;

    // Now we renumber samp_vars, opt_sampl_vars, weights
    map_var(sampl_vars, map_here_to_there);
    map_var(opt_sampl_vars, map_here_to_there);
    for(auto& cl: clauses) map_cl(cl, map_here_to_there);
    for(auto& cl: red_clauses) map_cl(cl, map_here_to_there);
    if (weighted) {
        map<uint32_t, Weight> new_weights;
        for(auto& w: weights)
            new_weights[map_here_to_there[w.first]] = w.second;
        weights = new_weights;
    } else {
        assert(weights.empty());
    }
}

DLL_PUBLIC void SimplifiedCNF::set_all_clauses(vector<vector<CMSat::Lit>>&& cls,
        vector<vector<CMSat::Lit>>&& red) {
    clauses = std::move(cls);
    red_clauses = std::move(red);
}

DLL_PUBLIC void SimplifiedCNF::renumber_vars(const vector<uint32_t>& map_here_to_there, uint32_t new_nvars) {
    constexpr uint32_t m = numeric_limits<uint32_t>::max();
    assert(map_here_to_there.size() >= nvars);
    map<uint32_t, CMSat::Lit> upd_vmap;
    for(const auto& [o,n]: orig_to_new_var) {
        // with AIGs, the defs are over the orig vars and stay: one that leaves the CNF needs one
        if (need_aig && n != CMSat::lit_Undef && map_here_to_there[n.var()] == m) assert(defined(o));
        if (n == CMSat::lit_Undef || map_here_to_there[n.var()] == m) continue;
        upd_vmap[o] = CMSat::Lit(map_here_to_there[n.var()], n.sign());
    }
    orig_to_new_var = upd_vmap;
    for(auto& v: sampl_vars) { assert(map_here_to_there[v] != m); v = map_here_to_there[v]; }
    for(auto& v: opt_sampl_vars) { assert(map_here_to_there[v] != m); v = map_here_to_there[v]; }
    sort(sampl_vars.begin(), sampl_vars.end());
    sort(opt_sampl_vars.begin(), opt_sampl_vars.end());
    for(auto& cl: clauses) for(auto& l: cl) {
        assert(map_here_to_there[l.var()] != m);
        l = CMSat::Lit(map_here_to_there[l.var()], l.sign());
    }
    for(auto& cl: red_clauses) for(auto& l: cl) {
        assert(map_here_to_there[l.var()] != m);
        l = CMSat::Lit(map_here_to_there[l.var()], l.sign());
    }
    if (weighted) {
        map<uint32_t, Weight> new_weights;
        for(auto& w: weights) {
            assert(map_here_to_there[w.first] != m);
            new_weights[map_here_to_there[w.first]] = w.second;
        }
        weights = new_weights;
    }
    nvars = new_nvars;
    defs.resize(std::max<size_t>(defs.size(), nvars));
}

DLL_PUBLIC uint32_t SimplifiedCNF::bce_2qbf(vector<vector<Lit>>& cls) const {
    vector<char> univ(nVars(), 0);
    for (const auto& [o, l] : orig_to_new_var) if (orig_sampl_vars.count(o)) univ[l.var()] = 1;
    vector<vector<uint32_t>> occ(2*nVars());
    for (uint32_t i = 0; i < cls.size(); i++) for (const auto& l : cls[i]) occ[l.toInt()].push_back(i);
    vector<char> removed(cls.size(), 0), queued(cls.size(), 1), in_cl(2*nVars(), 0);
    vector<uint32_t> todo(cls.size());
    std::iota(todo.rbegin(), todo.rend(), 0);

    // work is the literals looked at: the same on every machine
    uint64_t work = 0;
    const uint64_t max_work = 2000ULL*1000ULL*1000ULL;
    auto taut_resolvent = [&](const uint32_t other, const Lit on) {
        work += cls[other].size();
        for (const auto& l : cls[other]) if (l != on && in_cl[(~l).toInt()]) return true;
        return false;
    };
    uint32_t num_removed = 0;
    while (!todo.empty() && work < max_work) {
        const uint32_t at = todo.back();
        todo.pop_back();
        queued[at] = 0;
        if (removed[at]) continue;
        for (const auto& l : cls[at]) in_cl[l.toInt()] = 1;
        bool blocked = false;
        for (const auto& l : cls[at]) {
            if (univ[l.var()]) continue;
            blocked = true;
            for (const auto& other : occ[(~l).toInt()]) if (!removed[other] && !taut_resolvent(other, ~l)) {
                blocked = false;
                break;
            }
            if (blocked) break;
        }
        for (const auto& l : cls[at]) in_cl[l.toInt()] = 0;
        if (!blocked) continue;

        // only a clause that resolved with this one can be blocked now
        removed[at] = 1;
        num_removed++;
        for (const auto& l : cls[at]) for (const auto& other : occ[(~l).toInt()])
            if (!removed[other] && !queued[other]) {
                queued[other] = 1;
                todo.push_back(other);
            }
    }

    uint32_t j = 0;
    for (uint32_t i = 0; i < cls.size(); i++) if (!removed[i]) {
        if (i != j) cls[j] = std::move(cls[i]);
        j++;
    }
    cls.resize(j);
    return num_removed;
}

DLL_PUBLIC void SimplifiedCNF::write_simpcnf(const string& fname, bool red) const {
    uint32_t num_cls = clauses.size();
    ofstream outf;
    outf.open(fname.c_str(), std::ios::out);
    outf << "p cnf " << nvars << " " << num_cls << endl;
    if (weighted  &&  proj) outf << "c t pwmc" << endl;
    if (weighted  && !proj) outf << "c t wmc" << endl;
    if (!weighted &&  proj) outf << "c t pmc" << endl;
    if (!weighted && !proj) outf << "c t mc" << endl;
    if (weighted) {
        for(const auto& it: weights) {
            outf << "c p weight " << CMSat::Lit(it.first,false) << " "
                << *it.second.pos << " 0" << endl;

            outf << "c p weight " << CMSat::Lit(it.first,true) << " "
                << *it.second.neg << " 0" << endl;
        }
    }

    for(const auto& cl: clauses) outf << cl << " 0\n";
    if (red) for(const auto& cl: red_clauses)
        outf << "c red " << cl << " 0\n";

    if (n_no_touch) {
        outf << "c p no-touch ";
        for(uint32_t v = 0; v < n_no_touch; v++) outf << v+1 << " ";
        outf << "0\n";
    }

    //Add projection
    outf << "c p show ";
    auto sampl = sampl_vars;
    sort(sampl.begin(), sampl.end());
    for(const auto& v: sampl) {
        assert(v < nvars);
        outf << v+1  << " ";
    }
    outf << "0\n";
    outf << "c p optshow ";
    sampl = opt_sampl_vars;
    sort(sampl.begin(), sampl.end());
    for(const auto& v: sampl) {
        assert(v < nvars);
        outf << v+1  << " ";
    }
    outf << "0\n";
    set<uint32_t> set_opt_sampl_vars(opt_sampl_vars.begin(), opt_sampl_vars.end());
    vector<uint32_t> existential;
    for(uint32_t v = 0; v < nvars; v++) {
        if (set_opt_sampl_vars.count(v) == 0) {
            existential.push_back(v);
        }
    }
    outf << "c p exist ";
    sort(existential.begin(), existential.end());
    for(const auto& v: existential) {
        assert(v < nvars);
        outf << v+1  << " ";
    }
    outf << "0\n";
    outf << "c MUST MULTIPLY BY " << *multiplier_weight << " 0" << endl;
}

void SimplifiedCNF::set_def(const uint32_t v_orig, const aig_lit& def) {
    assert(need_aig);
    assert(v_orig < defs.size());
    assert(defs[v_orig] == nullptr);
    defs[v_orig] = def;
#ifdef VERBOSE_DEBUG
    std::cout << "setting def for orig var " << v_orig << endl;
    DepCache cache;
    const auto& s = get_dependent_vars_recursive(v_orig, cache);
    cout << "Dependent vars: ";
    for(const auto& d: s) cout << d+1 << " ";
    cout << endl;
#endif
}

// Returns NEW vars, i.e. < nVars()
// It is checked that it is correct and total
DLL_PUBLIC VarTypes
    SimplifiedCNF::get_var_types([[maybe_unused]] uint32_t verb, const string& str) const {
    assert(need_aig);
    set<uint32_t> input;
    set<uint32_t> input_orig;
    for (const auto& v: get_orig_sampl_vars()) {
        const auto it = orig_to_new_var.find(v);
        if (it == orig_to_new_var.end()) continue;
        const uint32_t cnf_var = it->second.var();
        /* cout << "c o input var: " << v+1 << " maps to cnf var " */
        /*      << cnf_var+1 << endl; */
        assert(cnf_var < nVars());
        input.insert(cnf_var);
        input_orig.insert(v);
    }
    struct P {
        P(uint32_t _o, uint32_t _n) : o(_o), n(_n) {}
        uint32_t o;
        uint32_t n;

        bool operator<(const P& other) const {
            assert(o != other.o);
            assert(n != other.n);
            return n < other.n;
        }
    };
    assert(input.size() == sampl_vars.size());
    set<P> to_define;
    for (uint32_t orig = 0; orig < num_defs(); orig++) {
        if (!get_orig_sampl_vars().count(orig) && !defined(orig)) {
            const auto it = orig_to_new_var.find(orig);
            assert(it != orig_to_new_var.end() && "if it hasn't been defined, it must be in CNF");
            const uint32_t new_var = it->second.var();
            /* cout << "c o to_define var: " << v+1 << " maps to cnf var " */
            /*  << cnf_var+1 << endl; */
            assert(new_var < nVars());
            to_define.insert({orig, new_var});
        }
    }
    set<P> extend_defined_vars;
    set<P> backw_synth_defined_vars;
    set<uint32_t> bve_defined_vars_orig;
    set<uint32_t> forced_vars_orig;
    set<uint32_t> scc_vars_orig;
    // The transitive dep sets would be up to #inputs long for every var: only
    // their size up to 2 and whether all of them are inputs are needed.
    struct DepSum {
        uint8_t num = 0;
        uint32_t single = 0;
        bool only_input = true;
        bool done = false;
    };
    vector<DepSum> sums(num_defs());
    {
        vector<char> is_dep;
        vector<uint32_t> dep_list;
        vector<const AIG*> ag_stack;
        vector<vector<uint32_t>> imm(num_defs());
        vector<std::pair<uint32_t, uint32_t>> st;
        auto add_leaf = [](DepSum& s, uint32_t u) {
            if (s.num == 0) { s.num = 1; s.single = u; }
            else if (s.num == 1 && s.single != u) s.num = 2;
        };
        for (uint32_t root = 0; root < num_defs(); root++) {
            if (!defined(root) || sums[root].done) continue;
            st.push_back({root, 0});
            while (!st.empty()) {
                auto& [v, idx] = st.back();
                if (idx == 0 && imm[v].empty()) {
                    dep_list.clear();
                    AIG::get_dependent_vars(defs[v], is_dep, dep_list, ag_stack, v);
                    for (uint32_t d : dep_list) is_dep[d] = 0;
                    imm[v] = dep_list;
                }
                if (idx < imm[v].size()) {
                    const uint32_t d = imm[v][idx++];
                    if (defined(d) && !sums[d].done) st.push_back({d, 0});
                    continue;
                }
                DepSum& s = sums[v];
                for (uint32_t d : imm[v]) {
                    if (!defined(d)) {
                        add_leaf(s, d);
                        if (!get_orig_sampl_vars().count(d)) s.only_input = false;
                    } else {
                        const DepSum& sd = sums[d];
                        if (!sd.only_input) s.only_input = false;
                        if (sd.num == 1) add_leaf(s, sd.single);
                        else if (sd.num == 2) s.num = 2;
                    }
                }
                s.done = true;
                vector<uint32_t>().swap(imm[v]);
                st.pop_back();
            }
        }
    }
    SLOW_DEBUG_DO({
        DepCache cache;
        for (uint32_t v = 0; v < num_defs(); v++) {
            if (!defined(v)) continue;
            const auto& deps = get_dependent_vars_recursive(v, cache);
            bool oi = true;
            for (const auto& d : deps) if (!get_orig_sampl_vars().count(d)) oi = false;
            release_assert(sums[v].only_input == oi);
            release_assert(sums[v].num == std::min<size_t>(deps.size(), 2));
            if (deps.size() == 1) release_assert(sums[v].single == deps[0]);
        }
    });
    for (uint32_t orig = 0; orig < num_defs(); orig++) {
        if (get_orig_sampl_vars().count(orig)) continue;
        if (!orig_to_new_var.count(orig)) {
            // Eliminated already from the CNF: either BVE, SCC, or forced
            assert(defs[orig] != nullptr && "if it is not in the CNF, it must be defined");
            const auto& s = sums[orig];
            if (s.num == 0) forced_vars_orig.insert(orig);
            else if (s.num == 1) scc_vars_orig.insert(orig);
            else bve_defined_vars_orig.insert(orig);
            continue;
        }

        // This var is NOT input and IS in the CNF
        if (!defined(orig)) continue;
        const uint32_t new_var = orig_to_new_var.at(orig).var();
        assert(new_var < nVars());
        if (sums[orig].only_input) {
            extend_defined_vars.insert({orig,new_var});
        } else {
            backw_synth_defined_vars.insert({orig,new_var});
        }
    }
    if (verb >= 1) {
        if (verb >= 2) {
            cout << "c o " << str << " orig_to_new: ";
            for(uint32_t i = 0; i < defs.size(); i++) {
                cout << i << " -> ";
                if (orig_to_new_var.count(i) == 0)
                    cout << "UNMAP";
                else
                    cout << orig_to_new_var.at(i);

                if (defined(i)) cout << "[DEF]";
                else          cout << "[UNDEF]";
                cout << ", ";
            }
            cout << endl;
        }

        cout << "c o " << str << " [get-var-types] Variable types in CNF:" << endl;
        cout << "c o " << str << " [get-var-types] Num input vars: " << input.size() << endl;
        if (verb >= 2) {
            cout << "c o " << str << " [get-var-types]   Input vars (new) : ";
            for(const auto& v: input) cout << v+1 << " ";
            cout << endl;
            cout << "c o " << str << " [get-var-types]   Input vars (orig): ";
            for(const auto& v: input_orig) cout << v+1 << " ";
            cout << endl;
        }

        cout << "c o " << str << " [get-var-types] Num to-define vars: " << to_define.size() << endl;
        if (verb >= 2) {
            cout << "c o " << str << " [get-var-types]   To-define vars (new) : ";
            for(const auto& v: to_define) cout << v.n+1 << " ";
            cout << endl;
            cout << "c o " << str << " [get-var-types]   To-define vars (orig): ";
            for(const auto& v: to_define) cout << v.o+1 << " ";
            cout << endl;
        }

        cout << "c o " << str << " [get-var-types] Num extend-defined vars: "
            << extend_defined_vars.size() << endl;
        if (verb >= 2) {
            cout << "c o " << str << " [get-var-types]   extend-defined vars (new) : ";
            for(const auto& v: extend_defined_vars) cout << v.n+1 << " ";
            cout << endl;
            cout << "c o " << str << " [get-var-types]   extend-defined vars (orig): ";
            for(const auto& v: extend_defined_vars) cout << v.o+1 << " ";
            cout << endl;
        }

        cout << "c o " << str << " [get-var-types] Num backward-synth-defined vars: "
            << backw_synth_defined_vars.size() << endl;
        if (verb >= 2) {
            cout << "c o " << str << " [get-var-types]   Backward-synth-defined vars (new) : ";
            for(const auto& v: backw_synth_defined_vars) cout << v.n+1 << " ";
            cout << endl;
            cout << "c o " << str << " [get-var-types]   Backward-synth-defined vars (orig): ";
            for(const auto& v: backw_synth_defined_vars) cout << v.o+1 << " ";
            cout << endl;
        }

        cout << "c o " << str << " [get-var-types] Num bve-defined vars: "
            << bve_defined_vars_orig.size() << endl;
        if (verb >= 2) {
            cout << "c o " << str << " [get-var-types]   bve-defined vars (orig): ";
            for(const auto& v: bve_defined_vars_orig) cout << v+1 << " ";
            cout << endl;
        }

        cout << "c o " << str << " [get-var-types] Num forced vars:      "
            << forced_vars_orig.size() << endl;
        if (verb >= 2) {
            cout << "c o " << str << " [get-var-types]   forced vars (orig):      ";
            for(const auto& v: forced_vars_orig) cout << v+1 << " ";
            cout << endl;
        }

        cout << "c o " << str << " [get-var-types] Num SCC vars:         "
            << scc_vars_orig.size() << endl;
        if (verb >= 2) {
            cout << "c o " << str << " [get-var-types]   SCC vars (orig):         ";
            for(const auto& v: scc_vars_orig) cout << v+1 << " ";
            cout << endl;
        }

        cout << "c o " << str << " [get-var-types] Total vars in ORIG CNF: " << defs.size() << endl;
        cout << "c o " << str << " [get-var-types] Total vars in NEW  CNF: " << nVars() << endl;
    }
    assert(input.size() + to_define.size() + extend_defined_vars.size() + backw_synth_defined_vars.size() == nVars());

    // extend-defined vars can be treateed as input vars
    for(const auto& v: extend_defined_vars) input.insert(v.n);

    /// Convert
    set<uint32_t> backw_synth_defined_new;
    for(const auto& v: backw_synth_defined_vars) backw_synth_defined_new.insert(v.n);
    set<uint32_t> to_define_new;
    for(const auto& v: to_define) to_define_new.insert(v.n);

    return VarTypes{input, to_define_new, backw_synth_defined_new};
}

DLL_PUBLIC CMSat::lbool SimplifiedCNF::evaluate(const vector<CMSat::lbool>& vals, uint32_t var, map<aig_lit, CMSat::lbool>& cache) const {
    assert(var < defs.size());
    assert(vals.size() == defs.size());
    for(uint32_t i = 0; i < vals.size(); i++) {
        if (orig_sampl_vars.count(i)) {
            assert(vals[i] != CMSat::l_Undef && "Original sampling variable must be defined in the sample");
        } else {
            assert(vals[i] == CMSat::l_Undef && "Non-original sampling variable must be undefined in the sample");
        }
    }
    if (defs[var] == nullptr) {
        cout << "ERROR: Variable " << var+1 << " not defined" << endl;
        assert(defs[var] != nullptr && "Must be defined");
        exit(EXIT_FAILURE);
    }
    return AIG::evaluate(vals, defs[var], defs, cache);
}

DLL_PUBLIC bool SimplifiedCNF::check_orig_sampl_vars_undefined() const {
    for(const auto& v: orig_sampl_vars) {
        if(defs[v] == nullptr) continue;
        if (defs[v]->type == AIGT::t_const) continue;
        if (defs[v]->type == AIGT::t_lit) {
            assert(orig_sampl_vars.count(defs[v]->var) && "If orig_sampl_var is defined to a literal, that literal must also be an orig_sampl_var");
            continue;
        }
        cerr << "ERROR: Orig sampl var " << v+1
            << " cannot be defined to an AIG other than"
            " a const or a lit pointing to another orig_sampl_var, but it is: "
            << defs[v] << endl;
        assert(false);
    }
    return true;
}

DLL_PUBLIC bool SimplifiedCNF::all_ys_defined() const {
    if (!need_aig) return true;
    for(uint32_t v = 0; v < defs.size(); v++) {
        if (orig_sampl_vars.count(v)) continue;
        if (!defined(v)) return false;
    }
    return true;
}

DLL_PUBLIC bool SimplifiedCNF::defs_invariant() const {
    check_cnf_sampl_sanity();

    if (!need_aig) return true;
    release_assert(orig_sampl_vars_set && "If need_aig, orig_sampl_vars_set must be set");
    release_assert(sampl_vars_set);
    release_assert(sampl_vars.size() <= opt_sampl_vars.size() && "We add to opt_sampl_vars via extend_synth in extend.cpp");
    release_assert(defs.size() >= nvars && "Defs size must be at least nvars, as nvars can only be smaller");
    assert(check_orig_sampl_vars_undefined());
    // Cycle check must run first: the checks below use get_dependent_vars_recursive,
    // which infinite-loops on cycles rather than detecting them.
    assert(check_aig_cycles());
    assert(check_all_opt_sampl_vars_depend_only_on_orig_sampl_vars());
    check_pre_post_backward_round_synth();
    check_all_vars_accounted_for();
    check_self_dependency();
    [[maybe_unused]] auto ret = get_var_types(0, "defs_invariant");
    SLOW_DEBUG_DO(check_synth_funs_randomly());
    return true;
}

// Orig vars this AIG depends on, recursively expanding defined vars. Iterative
// variable-level DFS with reused scratch buffers; dedup via per-frame epoch
// stamps. Results are unique but NOT sorted (callers only iterate).
DLL_PUBLIC const vector<uint32_t>& SimplifiedCNF::get_dependent_vars_recursive(const uint32_t orig_v, DepCache& dc) const {
    assert(need_aig);
    assert(defined(orig_v));

    auto& cache = dc.cache;
    {
        const auto top_it = cache.find(orig_v);
        if (top_it != cache.end()) return top_it->second;
    }

    // Scratch buffers, reused across calls via dc: sized to num orig vars, so
    // re-allocating them per call is the dominant cost on large CNFs.
    auto& is_dep = dc.is_dep;               // indexed by orig var id; cleared after each AIG query
    auto& aig_dep_list = dc.aig_dep_list;
    auto& ag_stack = dc.ag_stack;

    // Per-frame epoch stamp: merge_stamp[u] == frame.epoch means u is already in
    // that frame's `merged`. A child frame overwrites its ancestors' stamps, so it
    // restores them from `undo` when popped, before merging into its parent.
    auto& merge_stamp = dc.merge_stamp;
    auto& epoch_counter = dc.epoch_counter;

    struct Frame {
        uint32_t v;
        vector<uint32_t> imm;
        vector<uint32_t> merged;
        vector<uint64_t> undo; // old stamp of merged[i]
        size_t idx;
        uint64_t epoch;
    };
    vector<Frame> stack;
    stack.reserve(16);

    auto add_unique = [&](Frame& f, uint32_t u) {
        if (u >= merge_stamp.size()) merge_stamp.resize(u + 1, 0);
        if (merge_stamp[u] != f.epoch) {
            f.undo.push_back(merge_stamp[u]);
            merge_stamp[u] = f.epoch;
            f.merged.push_back(u);
        }
    };

    auto push_var = [&](uint32_t v) {
        Frame f;
        f.v = v;
        f.idx = 0;
        f.epoch = ++epoch_counter;
        aig_dep_list.clear();
        AIG::get_dependent_vars(defs[v], is_dep, aig_dep_list, ag_stack, v);
        f.imm = aig_dep_list;
        for (uint32_t d : aig_dep_list) is_dep[d] = 0;
        stack.push_back(std::move(f));
    };

    push_var(orig_v);
    while (!stack.empty()) {
        Frame& top = stack.back();
        if (top.idx < top.imm.size()) {
            uint32_t d = top.imm[top.idx++];
            if (!defined(d)) {
                add_unique(top, d);
            } else {
                auto cit = cache.find(d);
                if (cit != cache.end()) {
                    for (uint32_t u : cit->second) add_unique(top, u);
                } else {
                    push_var(d);
                }
            }
            continue;
        }

        uint32_t v = top.v;
        for (size_t i = top.merged.size(); i-- > 0;) merge_stamp[top.merged[i]] = top.undo[i];
        vector<uint32_t> result = std::move(top.merged);
        stack.pop_back();
        auto [it, _] = cache.emplace(v, std::move(result));
        if (!stack.empty()) {
            for (uint32_t u : it->second) add_unique(stack.back(), u);
        } else {
            return it->second;
        }
    }
    // Unreachable: orig_v is defined, so the loop always returns via the
    // stack.empty() branch above.
    static const vector<uint32_t> empty;
    return empty;
}

DLL_PUBLIC bool SimplifiedCNF::check_aig_cycles() const {
    release_assert(need_aig);

    // For cycle detection: 0 = unvisited, 1 = visiting, 2 = visited
    vector<int> state(defs.size(), 0);
    vector<uint32_t> path; // Current path for cycle reporting

    function<bool(uint32_t)> dfs = [&](uint32_t v) -> bool {
        if (state[v] == 2) return false; // Already fully visited
        if (state[v] == 1) {
            // Cycle detected!
            cout << "ERROR: Cycle detected in AIG dependencies!" << endl;
            cout << "Cycle path: ";
            bool in_cycle = false;
            for (const auto& p : path) {
                if (p == v) in_cycle = true;
                if (in_cycle) {
                    cout << p+1;
                    if (orig_to_new_var.count(p)) {
                        cout << "(CNF var " << orig_to_new_var.at(p).var()+1 << ")";
                    }
                    cout << " -> ";
                }
            }
            cout << v+1 << endl;
            return true;
        }

        if (!defined(v)) {
            state[v] = 2;
            return false;
        }

        state[v] = 1; // Mark as visiting
        path.push_back(v);

        // Get immediate dependencies from the AIG
        set<uint32_t> deps;
        AIG::get_dependent_vars(defs[v], deps, v);

        // Recursively check each dependency
        for (const auto& dep : deps) {
            if (dfs(dep)) {
                path.pop_back();
                return true;
            }
        }

        path.pop_back();
        state[v] = 2; // Mark as fully visited
        return false;
    };

    // Check all variables
    for (uint32_t v = 0; v < defs.size(); v++) {
        if (state[v] == 0 && defined(v)) {
            if (dfs(v)) {
                cout << "ERROR: Cycle found starting from variable " << v+1 << endl;
                release_assert(false && "Cycle detected in AIG dependencies");
            }
        }
    }
    return true;
}

DLL_PUBLIC void SimplifiedCNF::check_self_dependency() const {
    if (!need_aig) return;
    DepCache cache;
    for(uint32_t orig_v = 0; orig_v < defs.size(); orig_v ++) {
        if (orig_sampl_vars.count(orig_v)) {
            if (!defined(orig_v)) continue;
            if (defs[orig_v]->type == AIGT::t_lit) {
                release_assert(defs[orig_v]->var != orig_v && "Variable depends on itself? Also this is an orig sampl var defined to a literal that has the same var?");
                release_assert(orig_sampl_vars.count(defs[orig_v]->var) && "If orig_sampl_var is defined to a literal, that literal must also be an orig_sampl_var");
                continue;
            }
            if (defs[orig_v]->type == AIGT::t_const) {
                continue;
            }
            cerr << "ERROR:Orig sampl var " << orig_v+1 << " cannot be defined to an AIG other than literal or const, but it is: " << defs[orig_v] << endl;
            release_assert(false);
        }
        if (!defined(orig_v)) continue;

        // This checks for self-dependency
        get_dependent_vars_recursive(orig_v, cache);
    }
}

DLL_PUBLIC void SimplifiedCNF::check_cnf_vars() const {
    auto check = [](const vector<CMSat::Lit>& cl, uint32_t _nvars) {
        for(const auto& l: cl) {
            if (l.var() >= _nvars) {
                cout << "ERROR: Found a clause with a variable that has more variables than the number of variables we are supposed to have" << endl;
                cout << "cl: ";
                for(const auto& l2: cl) cout << l2 << " ";
                cout << endl;
                cout << "nvars: " << _nvars+1 << endl;
                exit(EXIT_FAILURE);
            }
            release_assert(l.var() < _nvars);
        }
    };

    // all clauses contain variables that are less than nvars
    for(const auto& cl: clauses) check(cl, nvars);
    for(const auto& cl: red_clauses) check(cl, nvars);

    // Now check orig_to_new_var covers all vars in the CNF
    if (!need_aig) return;
    unordered_set<uint32_t> vars_in_cnf;
    for(const auto& cl: clauses) {
        for(const auto& l: cl) {
            vars_in_cnf.insert(l.var());
        }
    }
    for(const auto& cl: red_clauses) {
        for(const auto& l: cl) {
            vars_in_cnf.insert(l.var());
        }
    }
    auto rev = get_new_to_orig_var_list();
    for(const auto& v: vars_in_cnf) {
        release_assert(v < nvars); // already checked above
        if (rev.count(v) == 0) {
            cout << "ERROR: Found a variable in CNF that is not mapped from any orig var" << endl;
            cout << "CNF var: " << v+1 << endl;
            exit(EXIT_FAILURE);
        }
    }
}

// all vars are either: in orig_sampl_vars, defined, or in the cnf
DLL_PUBLIC void SimplifiedCNF::check_all_vars_accounted_for() const {
    release_assert(need_aig);
    for(uint32_t v = 0; v < defs.size(); v ++) {
        if (orig_sampl_vars.count(v)) continue; // we'll get this as input
        if (defined(v)) continue; // already defined
        if (orig_to_new_var.count(v)) continue; // appears in CNF
        cout << "ERROR: Orig var " << v+1 << " is not defined, not in orig_sampl_vars, and not in cnf" << endl;
        release_assert(false && "All vars must be accounted for");
    }
}

DLL_PUBLIC bool SimplifiedCNF::check_all_opt_sampl_vars_depend_only_on_orig_sampl_vars() const {
    release_assert(need_aig);

    // Get reverse mapping from NEW vars to ORIG vars
    const auto new_to_orig_vars = get_new_to_orig_var_list();

    // Check each sampling variable
    DepCache cache;
    for(const auto& new_v : opt_sampl_vars) {
        release_assert(new_v < nvars);

        // Find the orig var(s) that map to this new var
        auto it = new_to_orig_vars.find(new_v);
        if (it == new_to_orig_vars.end()) {
            cout << "ERROR: Sampling variable in CNF (new: " << new_v+1
                << ") has no mapping in orig_to_new_var" << endl;
            release_assert(false && "All sampling vars must have orig mapping");
        }

        for(const auto& orig_lit : it->second) {
            const uint32_t orig_v = orig_lit.var();

            // Check if this orig var is an orig_sampl_var
            if (orig_sampl_vars.count(orig_v)) {
                // This is fine - it's an input variable
                continue;
            }

            // This orig var is NOT an orig_sampl_var
            // If it's defined, it must only depend on orig_sampl_vars
            release_assert(defined(orig_v) && "Non-orig-sampl var mapping to sampling var must be defined");
            /* if (defined(orig_v)) { */
            const auto& deps = get_dependent_vars_recursive(orig_v, cache);
            bool only_orig_sampl = true;
            for(const auto& dep_v : deps) {
                if (!orig_sampl_vars.count(dep_v)) {
                    only_orig_sampl = false;
                    cout << "ERROR: Sampling variable (new: " << new_v+1
                        << ", orig: " << orig_v+1 << ") depends on non-orig-sampl var "
                        << dep_v+1 << endl;
                    cout << "  Dependencies (orig): ";
                    for(const auto& d : deps) {
                        cout << d+1 << (orig_sampl_vars.count(d) ? "(orig)" : "(NOT-orig)") << " ";
                    }
                    cout << endl;
                }
            }
            if (!only_orig_sampl) {
                release_assert(false && "All sampling variables must depend only on orig_sampl_vars");
            }
        }
    }
    return true;
}

// this checks that NO unsat-define has been made yet
DLL_PUBLIC void SimplifiedCNF::check_pre_post_backward_round_synth() const {
    if (!need_aig) return;
    DepCache cache;
    map<uint32_t, set<uint32_t>> dependencies;
    for(const auto& [o, n] : orig_to_new_var) {
        release_assert(o < defs.size());
        release_assert(n != CMSat::lit_Undef && n.var() < nvars);
        if (orig_sampl_vars.count(o)) continue; // don't care about orig sampling vars
        if (defined(o)) {
            const auto& s = get_dependent_vars_recursive(o, cache);
            dependencies[o].insert(s.begin(), s.end());
            bool only_orig_sampl = true;
            for(const auto& v: s) {
                if (!orig_sampl_vars.count(v)) {
                    only_orig_sampl = false;
                    break;
                }
            }
            if (!after_backward_round_synth && !only_orig_sampl) {
                cout << "ERROR: Found a variable in CNF, orig: " << o+1 << " new: " << n.var()+1
                    << " that is defined in terms of non-orig-sampl-vars before backward round synth.";
                cout << endl << " in old: ";
                for(const auto& v: s) cout << v+1 << "( " << (orig_sampl_vars.count(v) ? "o" : "n") << " ) ";
                cout << endl << " in new: ";
                for(const auto& v: s) {
                    auto it = orig_to_new_var.find(v);
                    if (it == orig_to_new_var.end()) cout << "undef ";
                    else cout << it->second.var()+1 << "( " << (orig_sampl_vars.count(v) ? "o" : "n") << " ) ";
                }
                cout << endl;
                release_assert(false && "Before backward round synth, variables in CNF must be defined ONLY in terms of orig_sampl_vars (or marked Skolem)");
            }
        }
    }
    for(const auto& [o, dep] : dependencies) {
        release_assert(!orig_sampl_vars.count(o));
        for(const auto& v: dep) {
            // o depends on v
            if (orig_sampl_vars.count(v)) continue;
            auto it = dependencies.find(v);
            if (it == dependencies.end()) continue;
            if (it->second.count(o)) {
                // so v cannot depend on o
                cout << "ERROR: Found a dependency cycle between orig vars "
                    << o+1 << " and " << v+1 << endl;
                release_assert(false && "Dependency cycle found");
            }
        }

    }
}

DLL_PUBLIC void SimplifiedCNF::set_all_opt_indep() {
    opt_sampl_vars.clear();
    for(uint32_t i = 0; i < nvars; i++) opt_sampl_vars.push_back(i);
}

DLL_PUBLIC void SimplifiedCNF::add_opt_sampl_var(const uint32_t v) {
    assert(v < nvars);
    opt_sampl_vars.push_back(v);
}

DLL_PUBLIC void SimplifiedCNF::clean_idiotic_mccomp_weights() {
    set<uint32_t> opt_sampl_vars_s(opt_sampl_vars.begin(), opt_sampl_vars.end());
    set<uint32_t> to_remove;
    for(const auto& w: weights) {
        if (opt_sampl_vars_s.count(w.first) == 0) to_remove.insert(w.first);
    }
    if (to_remove.empty()) return;

    cout << "c o WARNING!!!! "
        << to_remove.size() << " weights removed that weren't in the (opt) sampling set" << endl;
    for(const auto& w: to_remove) weights.erase(w);
}

DLL_PUBLIC void SimplifiedCNF::check_cnf_sampl_sanity() const {
    release_assert(fg != nullptr);

    check_cnf_vars();
    std::unordered_set<uint32_t> sampl_vars_s(sampl_vars.begin(), sampl_vars.end());
    std::unordered_set<uint32_t> opt_sampl_vars_s(opt_sampl_vars.begin(), opt_sampl_vars.end());

    // sampling vars less than nvars
    for(const auto& v: opt_sampl_vars_s) {
        if (v >= nvars) {
            cout << "ERROR: Found a sampling var that is greater than the number of variables we are supposed to have" << endl;
            cout << "sampling var: " << v+1 << endl;
            cout << "nvars: " << nvars+1 << endl;
            exit(EXIT_FAILURE);
        }
        release_assert(v < nvars);
    }

    // all sampling vars are also opt sampling vars
    for(const auto& v: sampl_vars_s) {
        if (!opt_sampl_vars_s.count(v)) {
            cout << "ERROR: Found a sampling var that is not an opt sampling var: "
                << v+1 << endl;
            exit(EXIT_FAILURE);
        }
        release_assert(opt_sampl_vars_s.count(v));
    }

    // weights must be in opt sampling vars
    for(const auto& w: weights) {
        if (w.first >= nvars) {
            cout << "ERROR: Found a weight that is greater than the number of variables we are supposed to have" << endl;
            cout << "weight var: " << w.first+1 << endl;
            cout << "nvars: " << nvars+1 << endl;
            exit(EXIT_FAILURE);
        }
        release_assert(w.first < nvars);
        if (opt_sampl_vars_s.count(w.first) == 0) {
            // Idiotic but we allow 1/1 weights, even though they are useless
            if (w.second.pos->is_one() && w.second.neg->is_one()) continue;

            cout << "ERROR: Found a weight that is not an (opt) sampling var: "
                << w.first+1 << endl;
            exit(EXIT_FAILURE);
        }
        release_assert(opt_sampl_vars_s.count(w.first));
    }
}

// Gives all the orig lits that map to this variable
DLL_PUBLIC map<uint32_t, vector<CMSat::Lit>> SimplifiedCNF::get_new_to_orig_var_list() const {
    map<uint32_t, vector<CMSat::Lit>> ret;
    for(const auto& p: orig_to_new_var) {
        const CMSat::Lit l = p.second;
        if (l != CMSat::lit_Undef) {
            ret[l.var()].emplace_back(p.first, l.sign());
        }
    }
    return ret;
}

// Gives an example lit, sometimes good enough
DLL_PUBLIC map<uint32_t, CMSat::Lit> SimplifiedCNF::get_new_to_orig_var() const {
    map<uint32_t, CMSat::Lit> ret;
    for(const auto& [origv, l]:  orig_to_new_var) {
        assert(l != CMSat::lit_Undef);
        ret[l.var()] = CMSat::Lit(origv, l.sign());
    }
    return ret;
}

DLL_PUBLIC uint32_t SimplifiedCNF::new_vars(uint32_t vars) {
    nvars+=vars;
    for(uint32_t i = 0; i < vars; i++) {
        const uint32_t v = nvars-vars+i;
        orig_to_new_var[defs.size()] = CMSat::Lit(v, false);
        defs.push_back(aig_lit());
    }
    return nvars;
}
DLL_PUBLIC uint32_t SimplifiedCNF::new_var() {
    const uint32_t v = nvars;
    nvars++;
    orig_to_new_var[defs.size()] = CMSat::Lit(v, false);
    defs.push_back(aig_lit());
    return nvars;
}

DLL_PUBLIC void SimplifiedCNF::start_with_clean_sampl_vars() {
    assert(sampl_vars.empty());
    assert(opt_sampl_vars.empty());
    for(uint32_t i = 0; i < nvars; i++) sampl_vars.push_back(i);
    for(uint32_t i = 0; i < nvars; i++) opt_sampl_vars.push_back(i);
}

DLL_PUBLIC void SimplifiedCNF::check_var(const uint32_t v) const {
    if (v >= nVars()) {
        cout << "ERROR: Tried to access a variable that is too large" << endl;
        cout << "var: " << v+1 << endl;
        cout << "nvars: " << nVars() << endl;
        release_assert(v < nVars());
        exit(EXIT_FAILURE);
    }
}

DLL_PUBLIC void SimplifiedCNF::check_clause(const vector<CMSat::Lit>& cl) const {
    for(const auto& l: cl) check_var(l.var());
}

DLL_PUBLIC void SimplifiedCNF::clear_orig_sampl_defs() {
    for(const auto& v: orig_sampl_vars) defs[v] = aig_lit();
}

DLL_PUBLIC void SimplifiedCNF::check_red_cls_deriveable() const {
  auto debug_sat = std::make_unique<MetaSolver>();
  debug_sat->new_vars(nVars());
  debug_sat->set_verbosity(0);
  for(const auto& cl: clauses) debug_sat->add_clause(cl);

  for(const auto& cl: red_clauses) {
    vector<CMSat::Lit> assumps;
    assumps.reserve(cl.size());
    for(const auto& l: cl) assumps.push_back(~l);
    auto ret = debug_sat->solve(&assumps);
    assert(ret != CMSat::l_Undef);
    if (ret != CMSat::l_False) {
      cout << "ERROR: clause: " << cl << " is not deriveable from irredundant clauses!" << endl;
      cout << "       did you inject a redundant clause that is not a consequence of irredundant clauses?" << endl;
      exit(EXIT_FAILURE);
    }
  }
}
DLL_PUBLIC void AIG::count_aig_nodes_batch(const AIG* aig, uint64_t epoch, size_t& count) {
    if (!aig) return;
    if (aig->visit_epoch == epoch) return;
    std::vector<const AIG*> stack;
    aig->visit_epoch = epoch;
    stack.push_back(aig);
    while (!stack.empty()) {
        const AIG* n = stack.back(); stack.pop_back();
        ++count;
        if (n->type == AIGT::t_and) {
            const AIG* ln = n->l.get();
            const AIG* rn = n->r.get();
            if (ln && ln->visit_epoch != epoch) { ln->visit_epoch = epoch; stack.push_back(ln); }
            if (rn && rn != ln && rn->visit_epoch != epoch) { rn->visit_epoch = epoch; stack.push_back(rn); }
        }
    }
}

DLL_PUBLIC size_t AIG::count_aig_nodes_fast(const std::vector<aig_lit>& roots) {
    const uint64_t epoch = next_visit_epoch();
    size_t count = 0;
    for (const auto& r : roots) {
        if (r) count_aig_nodes_batch(r.get(), epoch, count);
    }
    return count;
}

DLL_PUBLIC size_t AIG::count_aig_nodes_fast(aig_lit const& root) {
    if (!root) return 0;
    const uint64_t epoch = next_visit_epoch();
    size_t count = 0;
    count_aig_nodes_batch(root.get(), epoch, count);
    return count;
}

DLL_PUBLIC aig_lit AIG::simplify_aig(aig_lit aig) {
    const size_t original_nodes = count_aig_nodes_fast(aig);
    aig_lit result = aig;

    // Perform CSE
    {
        map<AIGKey, aig_node_ptr> cse_map;
        unordered_map<const AIG*, aig_node_ptr> cache;
        result = simplify_cse(result, cse_map, cache);
    }

    // Never return a result larger than the original
    if (count_aig_nodes_fast(result) > original_nodes) return aig;
    return result;
}

DLL_PUBLIC void SimplifiedCNF::rewrite_aigs(const uint32_t verb, bool balance) {
    assert(need_aig);
    AIGRewriter rw;
    rw.rewrite_all(defs, verb, balance);
}

DLL_PUBLIC aig_lit AIG::rewrite_aig(const aig_lit& aig) {
    if (!aig) return aig_lit();
    AIGRewriter rw;
    return rw.rewrite(aig);
}

DLL_PUBLIC void AIG::simplify_aigs(const uint32_t verb, vector<aig_lit>& defs) {
    const double my_time = cpuTime();
    size_t before;
    size_t after;
    // before calc
    {
        const uint64_t epoch = next_visit_epoch();
        size_t count = 0;
        for(const auto& aig: defs) count_aig_nodes_batch(aig.get(), epoch, count);
        before = count;
    }

    // Save originals and per-AIG node counts for revert
    vector<aig_lit> originals = defs;
    vector<size_t> original_node_counts(defs.size());
    for (size_t i = 0; i < defs.size(); i++) {
        original_node_counts[i] = count_aig_nodes_fast(defs[i]);
    }

    auto phase = [&](const char* name) {
        if (verb < 2) return;
        cout << "c o [synth] AIG simplify: " << name << " done, "
             << defs.size() << " defs, T: " << std::setprecision(2)
             << std::fixed << cpuTime() - my_time << endl;
    };

    // perform CSE
    {
        map<AIGKey, aig_node_ptr> cse_map;
        unordered_map<const AIG*, aig_node_ptr> cache2;
        for(auto& aig: defs) aig = simplify_cse(aig, cse_map, cache2);
        phase("CSE");
    }

    // Revert individual AIGs that grew
    for (size_t i = 0; i < defs.size(); i++) {
        if (count_aig_nodes_fast(defs[i]) > original_node_counts[i]) {
            defs[i] = originals[i];
        }
    }

    //after calc
    {
        const uint64_t epoch = next_visit_epoch();
        size_t count = 0;
        for(const auto& aig: defs) count_aig_nodes_batch(aig.get(), epoch, count);
        after = count;
    }

    if (verb >= 1) {
        cout << "c o [synth] AIG simplify: before " << before/1000 << "k nodes"
             << ", after " << after/1000 << "k nodes"
             << ", diff " << ((int64_t)before - (int64_t)after)/1000  << "k nodes"
             << " T: " << std::setprecision(2) << std::fixed << cpuTime() - my_time
             << endl;
    }
}

// CSE rebuild. Each AND node is keyed on (type, var, l_nid, l_neg, r_nid, r_neg).
// Only the AND *node* is shared; the outer edge sign is applied by the caller.
// Iterative post-order — see AIG::simplify for the reasoning.
aig_lit AIG::simplify_cse(aig_lit aig, map<AIGKey, aig_node_ptr>& cse_map, unordered_map<const AIG*, aig_node_ptr>& cache) {
    if (!aig) return aig_lit();

    auto build_leaf = [&](const AIG* src) -> aig_node_ptr {
        // Leaves are keyed for dedup across the whole simplification pass.
        AIGKey key(src->type, src->var, 0, false, 0, false);
        auto cit = cse_map.find(key);
        if (cit != cse_map.end()) { cache[src] = cit->second; return cit->second; }
        auto node = make_shared<AIG>();
        node->type = src->type;
        node->var = src->var;
        cse_map[key] = node;
        cache[src] = node;
        return node;
    };

    struct Frame { const AIG* src; bool children_done; };
    std::vector<Frame> stack;
    stack.reserve(64);
    stack.push_back({aig.get(), false});

    while (!stack.empty()) {
        Frame& f = stack.back();
        const AIG* src = f.src;
        if (src == nullptr || cache.count(src)) { stack.pop_back(); continue; }
        if (src->type == AIGT::t_const || src->type == AIGT::t_lit) {
            build_leaf(src);
            stack.pop_back();
            continue;
        }
        assert(src->type == AIGT::t_and);
        if (!f.children_done) {
            f.children_done = true;
            const AIG* ln = src->l.get();
            const AIG* rn = src->r.get();
            stack.push_back({rn, false});
            stack.push_back({ln, false});
        } else {
            auto it_l = cache.find(src->l.get());
            auto it_r = cache.find(src->r.get());
            aig_node_ptr ln = (it_l != cache.end()) ? it_l->second : nullptr;
            aig_node_ptr rn = (it_r != cache.end()) ? it_r->second : nullptr;
            aig_lit le(ln, src->l.neg);
            aig_lit re(rn, src->r.neg);
            // Canonicalise operand order for AND (commutative).
            if (le.get() && re.get() && le->nid < re->nid) std::swap(le, re);
            AIGKey key(src->type, src->var, le.get() ? le->nid : 0, le.neg,
                                           re.get() ? re->nid : 0, re.neg);
            auto cit = cse_map.find(key);
            if (cit != cse_map.end()) { cache[src] = cit->second; stack.pop_back(); continue; }

            auto node = make_shared<AIG>();
            node->type = src->type;
            node->var = src->var;
            node->l = le;
            node->r = re;
            cse_map[key] = node;
            cache[src] = node;
            stack.pop_back();
        }
    }

    auto it = cache.find(aig.get());
    aig_node_ptr root = (it != cache.end()) ? it->second : nullptr;
    return aig_lit(root, aig.neg);
}

// Rebuild the AIG bottom-up through new_and/new_const/new_lit (running algebraic
// simplifications). Cache holds each node's rebuilt positive-edge form; outer sign
// applied on return. Iterative post-order — recursion can blow the stack on deep
// interpolant AIGs.
DLL_PUBLIC vector<vector<uint32_t>> SimplifiedCNF::find_disconnected() const {
  vector<int> var_to_bag(nvars, -1);
  map<int, vector<int>> bag_to_vars;
  int bag_id = 0;
  set<int> bags;

  auto move_to_bag = [&](int bid, int v) {
    if (var_to_bag[v] == bid) return;
    if (var_to_bag[v] == -1) {
      var_to_bag[v] = bid;
      bag_to_vars[bid].push_back(v);
      return;
    }
    assert (var_to_bag[v] != bid);
    int old_bid = var_to_bag[v];
    for(const auto& vv: bag_to_vars[old_bid]) var_to_bag[vv] = bid;
    bag_to_vars[bid].insert(bag_to_vars[bid].end(), bag_to_vars[old_bid].begin(), bag_to_vars[old_bid].end());
    bag_to_vars.erase(old_bid);
    bags.erase(old_bid);
  };

  for(const auto& cl: clauses) {
    if (cl.size() == 0) continue;
    set<int> vars_in_cl;
    for(const auto& l: cl) vars_in_cl.insert(l.var());

    bool found = false;
    for(const auto& v: vars_in_cl) {
      if (var_to_bag[v] != -1) {
        found = true;
        int bid = var_to_bag[v];
        for(const auto& vv: vars_in_cl) move_to_bag(bid, vv);
        break;
      }
    }
    if (!found) {
      bag_to_vars[bag_id] = vector<int>();
      for(const auto& v: vars_in_cl) {
        var_to_bag[v] = bag_id;
        bag_to_vars[bag_id].push_back(v);
      }
      bags.insert(bag_id);
      bag_id++;
    }
  }
  for(uint32_t i = 0; i < nvars; i++) {
    if (var_to_bag[i] == -1) {
      bag_to_vars[bag_id] = vector<int>();
      bag_to_vars[bag_id].push_back(i);
      var_to_bag[i] = bag_id;
      bags.insert(bag_id);
      bag_id++;
    }
  }

  vector<vector<uint32_t>> res;
  for(const auto& b: bags) {
    /* cout << "c Found bag " << b << " with vars: "; */
    /* for(const auto& v: bag_to_vars[b]) cout << v << " "; */
    /* cout << endl; */
    vector<uint32_t> bag_vars;
    for(const auto& v: bag_to_vars[b]) bag_vars.push_back(v);
    res.push_back(bag_vars);
  }

  // Check
  uint32_t total_vars = 0;
  for(const auto& b: bags) total_vars += bag_to_vars[b].size();
  /* cout << "c Found " << bags.size() << " bags with total vars: " << total_vars << endl; */
  /* cout << "c Total vars in formula: " << dat.nvars << endl; */
  vector<int> count_vars(nvars, 0);
  for(const auto& b: bags) {
    assert(bag_to_vars[b].size() > 0);
    for(const auto& v: bag_to_vars[b]) count_vars[v]++;
  }
  for(uint32_t i = 0; i < nvars; i++) {
    if (count_vars[i] != 1) {
      cout << "c ERROR: var " << i << " occurs in " << count_vars[i] << " bags" << endl;
      cout << "var_to_bag[" << i << "] = " << var_to_bag[i] << endl;
      release_assert(false);
    }
  }
  release_assert(total_vars == nvars);

  for(auto& b: res) std::sort(b.begin(), b.end());
  return res;
}


set_get_macro(bool, distill)
set_get_macro(bool, intree)
set_get_macro(bool, bve_pre_simplify)
set_get_macro(int, simp)
set_get_macro(bool, or_gate_based)
set_get_macro(bool, xor_gates_based)
set_get_macro(bool, probe_based)
set_get_macro(uint32_t, backw_max_confl)
set_get_macro(bool, gauss_jordan)
set_get_macro(bool, ite_gate_based)
set_get_macro(bool, irreg_gate_based)
set_get_macro(double, no_gates_below)
set_get_macro(string, specified_order_fname)
set_get_macro(string, dump_restart_aig)
set_get_macro(uint32_t, verb)
set_get_macro(uint32_t, extend_max_confl)
set_get_macro(uint32_t, unate_def_max_confl)
set_get_macro(uint32_t, unate_def_max_confl_total)
set_get_macro(int, unate_def_eq)
set_get_macro(uint32_t, unate_def_eq_max_per_var)
set_get_macro(uint32_t, unate_def_eq_max_confl)
set_get_macro(uint32_t, unate_def_eq_dry_streak)
set_get_macro(int, unate_def_eq_noninput)
set_get_macro(int, oracle_find_bins)
set_get_macro(double, cms_glob_mult)
set_get_macro(int, cms_abs_budget)
set_get_macro(int, cms_sweep)
set_get_macro(string, cms_oracle_dump)
set_get_macro(int, extend_ccnr)
set_get_macro(uint32_t, seed)
