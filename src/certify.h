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
#include "config.h"
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

namespace ArjunInt {

struct CadicalProver;

// Proves clauses from a set of them, each by unit propagation if that is enough, otherwise with CaDiCaL. Writes the
// steps as LRAT text. Literals are as in DIMACS.
class ImpliedProver {
public:
    ImpliedProver(std::string& out, uint32_t num_vars);
    ~ImpliedProver();
    ImpliedProver(const ImpliedProver&) = delete;
    ImpliedProver& operator=(const ImpliedProver&) = delete;

    // It gets the next ID
    void add_given(std::vector<int> cl);
    // ID of the clause, 0 if it does not follow, or, with unknown set, if it needs more than max_confl conflicts.
    // max_confl 0: only propagation, < 0: no limit
    uint64_t prove(std::vector<int> cl, int max_confl, bool& unknown);

    struct Stats { uint64_t given = 0, propagated = 0, solved = 0; };
    [[nodiscard]] const Stats& get_stats() const { return stats; }

private:
    friend struct CadicalProver;
    struct Cl { size_t start; uint32_t size; uint64_t id; };
    struct Watch { uint32_t cl; int blocker; };
    struct ClauseHash { size_t operator()(const std::vector<int>& cl) const; };
    static constexpr uint32_t no_reason = UINT32_MAX;

    static size_t idx(const int l) { return 2 * (size_t)std::abs(l) + (l < 0); }
    [[nodiscard]] int val(const int l) const { return l > 0 ? vals[l] : -vals[-l]; }
    static bool normalize(std::vector<int>& cl); // false: always true
    void attach(const std::vector<int>& cl, uint64_t id);
    void enqueue(int l, uint32_t reason);
    uint32_t propagate(); // the false clause, or no_reason
    void propagate_top();
    uint64_t write_step(const std::vector<int>& cl, const std::vector<uint64_t>& hints);
    [[nodiscard]] std::vector<uint64_t> hints_of(uint32_t confl, const std::vector<int>& cl);

    std::string& out;
    Stats stats;
    uint64_t next_id = 1;
    uint64_t empty_id = 0;
    std::vector<int> lits;
    std::vector<Cl> cls;
    std::vector<std::vector<Watch>> watches;
    std::vector<int8_t> vals;
    std::vector<uint32_t> reason, trail_pos;
    std::vector<uint64_t> unit_id; // of the variables set without assumptions
    std::vector<char> seen;
    std::vector<int> trail;
    size_t qhead = 0;
    std::unordered_map<std::vector<int>, uint64_t, ClauseHash> have;
    std::vector<std::pair<std::vector<int>, uint64_t>> given;
    std::unique_ptr<CadicalProver> cadical;
};

struct IndepChange {
    const std::vector<uint32_t>& sampl; // the projection of the input
    const ArjunNS::Arjun::IndepInfo& minimized;
};

// Proves that cnf and its definitions have the projected models of input, the clauses as they are in the file.
// See spec-certify.md. False, with the reason in err, if it cannot.
bool write_certificate(const ArjunNS::SimplifiedCNF& cnf, const std::vector<std::vector<CMSat::Lit>>& input,
        bool unsat, const std::string& fname, const Config& conf, std::string& err,
        ArjunNS::Arjun::Certified* certified, const IndepChange* change = nullptr);

}
