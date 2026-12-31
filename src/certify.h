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

#pragma once

#include "arjun.h"
#include "certify_format.h"
#include "config.h"
#include <cstdio>
#include <functional>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

namespace ArjunInt {

struct CadicalProver;

// Proves clauses from a set of them, each by unit propagation if that is enough, otherwise with CaDiCaL. Writes the
// steps. Literals are as in DIMACS.
// The steps of one part of the proof, in a file: only at its end it is known which of them are needed
class StepLog {
public:
    explicit StepLog(std::string fname);
    ~StepLog();
    StepLog(const StepLog&) = delete;
    StepLog& operator=(const StepLog&) = delete;

    void add(uint64_t id, const std::vector<int>& cl, const std::vector<uint64_t>& hints);
    // Writes the steps that ids need to out, with new IDs, also in ids, then forgets all. False if the file does not work
    [[nodiscard]] bool finish(ProofFormat& out, std::vector<uint64_t>& ids);

private:
    void put(uint64_t n);

    std::string fname;
    FILE* file = nullptr;
    std::string buf;
    uint64_t size = 0;
    uint64_t first_id = 0;
    std::vector<uint64_t> step_at;
};

class ImpliedProver {
public:
    ImpliedProver(StepLog& steps, uint32_t num_vars);
    ~ImpliedProver();
    ImpliedProver(const ImpliedProver&) = delete;
    ImpliedProver& operator=(const ImpliedProver&) = delete;

    // It gets the next ID. gate: the clause is part of the definition of this variable
    void add_given(std::vector<int> cl, int gate = 0);
    // var is the AND of a and b, or is lit: which cases to look at if propagation is not enough
    void add_gate(int var, int a, int b) { gates[var] = {a, b, ++num_gates}; }
    void add_def(int var, int lit) { gates[var] = {lit, 0, ++num_gates}; }
    // ID of the clause, 0 if it does not follow, or, with unknown set, if it needs more than max_confl conflicts.
    // max_confl 0: only propagation and a few cases of the definitions, < 0: no limit
    // use_defs: search in the definitions, too
    uint64_t prove(std::vector<int> cl, int max_confl, bool& unknown, bool use_defs = true);

    // Clauses that are already proved, with their IDs
    struct Hint { const std::vector<int>* cl; uint64_t id; };
    // cl by unit propagation over the hints, in this order. Those that do not help are dropped. 0 if it does not work
    uint64_t replay(std::vector<int> cl, const std::vector<Hint>& hints);
    // cl from the definitions of its variables and the hints, in any order. 0 if it does not work
    uint64_t prove_eliminated(std::vector<int> cl, const std::vector<Hint>& hints);
    [[nodiscard]] uint64_t find(std::vector<int> cl); // 0 if it is not there

    struct ClauseHash { size_t operator()(const std::vector<int>& cl) const; };
    template<class T> using ClauseMap = std::unordered_map<std::vector<int>, T, ClauseHash>;
    static bool normalize(std::vector<int>& cl); // false: always true

    struct Stats { uint64_t given = 0, propagated = 0, solved = 0, replayed = 0, split = 0, near = 0, eliminated = 0; };
    [[nodiscard]] const Stats& get_stats() const { return stats; }

private:
    friend struct CadicalProver;
    struct Cl { size_t start; uint32_t size; uint64_t id; };
    struct Watch { uint32_t cl; int blocker; };
    struct Gate { int a = 0, b = 0; uint32_t order = 0; };
    struct Given { std::vector<int> cl; uint64_t id; int gate; };
    static constexpr uint32_t no_reason = UINT32_MAX;

    static size_t idx(const int l) { return 2 * (size_t)std::abs(l) + (l < 0); }
    [[nodiscard]] int val(const int l) const { return l > 0 ? vals[l] : -vals[-l]; }
    void attach(const std::vector<int>& cl, uint64_t id, int gate = 0);
    void enqueue(int l, uint32_t reason);
    uint32_t propagate(); // the false clause, or no_reason
    uint32_t propagate_watches(std::vector<std::vector<Watch>>& all, int f);
    uint32_t propagate_near(int v);
    void undo(size_t to);
    [[nodiscard]] int find_split(const std::vector<int>& cl) const;
    // The false clause, once the literals of cl are false. Adds a step for each case that is closed
    uint32_t refute(std::vector<int>& cl, int& max_splits);
    void set_near(const std::vector<int>& cl);
    [[nodiscard]] std::vector<uint64_t> hints_by_cases(std::vector<int>& cl); // none if this is not enough
    void propagate_top();
    void attach_given();
    uint64_t write_step(const std::vector<int>& cl, const std::vector<uint64_t>& hints);
    [[nodiscard]] std::vector<uint64_t> hints_of(uint32_t confl, const std::vector<int>& cl);

    StepLog& steps;
    Stats stats;
    uint64_t next_id = 1;
    uint64_t empty_id = 0;
    std::vector<int> lits;
    std::vector<Cl> cls;
    std::vector<std::vector<Watch>> watches, gate_watches;
    std::vector<int8_t> vals;
    std::vector<uint32_t> reason, trail_pos;
    std::vector<uint64_t> unit_id; // of the variables set without assumptions
    std::vector<int8_t> replay_vals;
    std::vector<Gate> gates; // by variable, a 0: none, b 0: it is a
    uint32_t num_gates = 0;
    std::vector<int> gate_of; // by clause
    std::vector<std::vector<uint32_t>> cls_of_gate;
    // If only_near, the definitions of other variables than those of the clause are left out: they are most of the work
    bool only_near = false;
    bool only_hints = false; // and of the other clauses only those in near_cls
    std::vector<uint32_t> near;
    uint32_t near_now = 0;
    std::vector<std::vector<uint32_t>> near_cls; // the clauses of the near definitions, by variable
    std::vector<int> near_vars; // that have any
    std::vector<char> seen;
    std::vector<int> trail;
    size_t qhead = 0;
    ClauseMap<uint64_t> have;
    std::vector<Given> given;
    std::unique_ptr<CadicalProver> cadical, cadical_no_defs;
};

struct IndepChange {
    const std::vector<uint32_t>& sampl; // the projection of the input
    const ArjunNS::Arjun::IndepInfo& minimized;
};

// Proves that cnf and its definitions have the projected models of input, the clauses as they are in the file.
// See spec-certify.md, or with unicert in the other format. False, with the reason in err, if it cannot.
bool write_certificate(const ArjunNS::SimplifiedCNF& cnf, const std::vector<std::vector<CMSat::Lit>>& input,
        bool unsat, const std::string& fname, const Config& conf, std::string& err,
        ArjunNS::Arjun::Certified* certified, const IndepChange* change = nullptr,
        ArjunNS::Arjun::UniCert* unicert = nullptr);

}
