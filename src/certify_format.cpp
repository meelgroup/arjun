/*
 Arjun

 Copyright (c) 2020, Mate Soos and Kuldeep S. Meel. All rights reserved.

 SPDX-License-Identifier: MIT
 */

#include "certify_format.h"
#include "constants.h"

#include <algorithm>
#include <charconv>
#include <gmpxx.h>

using namespace ArjunInt;
using std::set;
using std::string;
using std::vector;

static constexpr size_t buf_size = 1U << 20;

static void add_num(string& out, const int64_t n) {
    char num[24];
    out.append(num, std::to_chars(num, num + sizeof(num), n).ptr);
}

static void put(string& out, const int64_t n) {
    add_num(out, n);
    out += ' ';
}

// --- TextFormat

TextFormat::TextFormat(const string& fname) : f(fname, std::ios::binary) {}

void TextFormat::flush() {
    f.write(out.data(), out.size());
    out.clear();
}

void TextFormat::change_projection(const set<int>&, const set<int>&, const set<int>& to) {
    kind = 'e';
    out += "q ";
    put(out, to.size());
    for (const auto& v : to) put(out, v);
    out += '\n';
}

void TextFormat::flip(const Clauses& classes) {
    kind = 'e';
    for (const auto& c : classes) {
        out += "f ";
        for (const auto& v : c) put(out, v);
        out += "0\n";
    }
}

void TextFormat::step(const uint64_t id, const vector<int>& cl, const vector<uint64_t>& hints) {
    put(out, id);
    for (const auto& l : cl) put(out, l);
    out += "0 ";
    for (const auto& h : hints) put(out, h);
    out += "0\n";
    if (out.size() > buf_size) flush();
}

void TextFormat::shown(const vector<uint64_t>& ids) {
    out += kind;
    out += ' ';
    put(out, ids.size());
    for (const auto& id : ids) put(out, id);
    out += '\n';
}

void TextFormat::define_and(int, const vector<int>& lits) {
    out += "n ";
    for (const auto& l : lits) put(out, l);
    out += "0\n";
}

void TextFormat::define(const int var, const int lit) {
    out += "d ";
    put(out, var);
    put(out, lit);
    out += "0\n";
}

bool TextFormat::finish() {
    flush();
    f.close();
    return !f.fail();
}

// --- UniCertFormat

template<class T> static void add_list(string& out, const T& xs) {
    out += '[';
    bool first = true;
    for (const auto& x : xs) {
        if (!first) out += ',';
        first = false;
        add_num(out, x);
    }
    out += ']';
}

UniCertFormat::UniCertFormat(ArjunNS::Arjun::UniCert& _cert, const int _nvars, const Clauses& _in, const set<int>& _proj) :
        cert(_cert), nvars(_nvars), in(_in), proj(_proj), last_var(_nvars) {
    // The functions of arjun.lib take a problem without weights
    if (cert.weighted) problem = call("unweighted", Address{cert.input});
}

void UniCertFormat::flush() {
    fwrite(out.data(), 1, out.size(), cert.out);
    out.clear();
}

void UniCertFormat::arg(Address a) { add_num(out, a); }
void UniCertFormat::arg(const string& value) { out += value; }

template<class... T> UniCertFormat::Address UniCertFormat::call(const char* fn, const T&... args) {
    add_num(out, cert.next);
    out += " := ";
    out += fn;
    ((out += ' ', arg(args)), ...);
    out += '\n';
    if (out.size() > buf_size) flush();
    return cert.next++;
}

string UniCertFormat::ints(const vector<int64_t>& xs) {
    string s;
    add_list(s, xs);
    return s;
}

// The sum of 2^v for all v in it
string UniCertFormat::bits(const std::set<int>& vars) {
    mpz_class s;
    for (const auto& v : vars) mpz_setbit(s.get_mpz_t(), v);
    return "=" + s.get_str();
}

void UniCertFormat::forget(const std::initializer_list<Address> xs) {
    out += "delete";
    for (const auto& x : xs) { out += ' '; add_num(out, x); }
    out += '\n';
}

void UniCertFormat::start(const Address f) {
    implied = call("start", f);
    steps.clear();
}

// A clause with ID i is at place i-1
void UniCertFormat::step(uint64_t, const vector<int>& cl, const vector<uint64_t>& hints) {
    if (!steps.empty()) steps += ',';
    steps += '[';
    add_list(steps, cl);
    steps += ",[";
    for (size_t i = 0; i < hints.size(); i++) {
        if (i > 0) steps += ',';
        add_num(steps, (int64_t)hints[i] - 1);
    }
    steps += "]]";
    if (steps.size() > buf_size) learn();
}

void UniCertFormat::learn() {
    if (steps.empty()) return;
    const Address d = call("learn", implied, "[" + steps + "]");
    forget({implied});
    implied = d;
    steps.clear();
}

void UniCertFormat::then(const Address reduced) {
    if (total == -1) { total = reduced; return; }
    const Address both = call("chain", total, reduced);
    forget({total, reduced});
    total = both;
}

void UniCertFormat::change_projection(const std::set<int>& _small, const std::set<int>& _big, const std::set<int>& _to) {
    part = Part::change;
    to = _to;
    formula = call("formula", problem);
    small = bits(_small);
    big = bits(_big);
    copies = call("twice", formula, small);
    start(copies);
}

void UniCertFormat::flip(const Clauses& classes) {
    part = Part::flip;
    group.assign(nvars + 1, 0);
    to = proj;
    for (size_t i = 0; i < classes.size(); i++) for (const auto& v : classes[i]) {
        group[v] = (int)i + 1;
        to.erase(v);
    }
    formula = call("formula", problem);
    start(formula);
}

void UniCertFormat::output() {
    part = Part::output;
    formula = call("formula", problem);
    start(formula);
}

void UniCertFormat::define_and(const int var, const vector<int>& lits) {
    release_assert(var == last_var + 1);
    last_var = var;
    if (!defs.empty()) defs += ',';
    defs += '[';
    add_num(defs, var);
    defs += ',';
    add_list(defs, lits);
    defs += ']';
}

void UniCertFormat::define(const int var, const int lit) {
    if (!defs.empty()) defs += ',';
    defs += '[';
    add_num(defs, var);
    defs += ",[";
    add_num(defs, lit);
    defs += "]]";
}

void UniCertFormat::input() {
    part = Part::input;
    to_defs = call("define", output_problem, "=" + std::to_string(last_var), "[" + defs + "]");
    with_defs = call("big", to_defs);
    formula = call("formula", with_defs);
    start(formula);
}

// The projection is `to` now
void UniCertFormat::changed(const Address reduced) {
    proj = to;
    const Address p = call("left", reduced);
    forget({problem});
    problem = p;
    then(reduced);
}

void UniCertFormat::shown(const vector<uint64_t>& ids) {
    learn();
    vector<int64_t> places(ids.begin(), ids.end());
    for (auto& p : places) p--;  // -1: always true, there is no clause for it
    switch (part) {
        case Part::change: {
            const Address d = call("determined", implied, formula, small, big, ints(places));
            forget({implied, formula, copies});
            if (was_output && cert.for_search) {
                cert.determined = d;
                cert.determines = to;
                return;
            }
            const Address r = call("reproject", d, problem, ints(vector<int64_t>(to.begin(), to.end())));
            forget({d});
            changed(r);
            return;
        }
        case Part::flip: {
            // ids: for each clause and group in it, first for the group that is last to appear. by: for each literal in a group
            vector<int64_t> by;
            size_t used = 0;
            vector<int> here;
            for (const auto& cl : in) {
                here.clear();
                for (const auto& l : cl)
                    if (const int g = group[std::abs(l)]; g && std::find(here.begin(), here.end(), g) == here.end()) here.push_back(g);
                used += here.size();
                for (const auto& l : cl)
                    if (const int g = group[std::abs(l)]; g) by.push_back(places.at(used - 1 - (std::find(here.begin(), here.end(), g) - here.begin())));
            }
            const Address r = call("flips", implied, problem, ints(vector<int64_t>(group.begin(), group.end())), ints(by));
            forget({implied, formula});
            changed(r);
            return;
        }
        case Part::output: {
            const string x = ints(places);
            output_problem = call("pick", implied, x, ints(vector<int64_t>(proj.begin(), proj.end())));
            to_output = call("follows", problem, implied, output_problem, x);
            if (cert.weighted) cert.kept = call("keep", implied, x);
            forget({implied, formula});
            return;
        }
        case Part::input: {
            const Address to_input = call("follows", with_defs, implied, problem, ints(places));
            const Address r = call("reduce", to_output, to_defs, to_input);
            forget({problem, to_output, to_defs, to_input, implied, formula, with_defs});
            then(r);
            problem = output_problem;
            was_output = true;
            return;
        }
    }
}

bool UniCertFormat::finish() {
    if (!cert.for_search) (void)call("simplified", total);
    flush();
    cert.problem = problem;
    cert.reduced = total;
    cert.shown = proj;
    if (cert.determined == -1) cert.determines = proj;
    return !ferror(cert.out);
}
