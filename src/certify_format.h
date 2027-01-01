/*
 Arjun

 Copyright (c) 2020, Mate Soos and Kuldeep S. Meel. All rights reserved.

 SPDX-License-Identifier: MIT
 */

#pragma once

#include "arjun.h"

#include <cstdint>
#include <fstream>
#include <set>
#include <string>
#include <vector>

namespace ArjunInt {

using Clauses = std::vector<std::vector<int>>;

// How write_certificate() writes the proof. The calls are in the order of the proof: for each part its start, the steps, and shown()
class ProofFormat {
public:
    virtual ~ProofFormat() = default;

    // The starts of the parts. The projection becomes `to`, which is `small` or `big`
    virtual void change_projection(const std::set<int>& small, const std::set<int>& big, const std::set<int>& to) = 0;
    // The first of each class is free and in the projection, it can be flipped together with the others
    virtual void flip(const Clauses& classes) = 0;
    virtual void output() = 0;
    virtual void input() = 0;

    virtual void step(uint64_t id, const std::vector<int>& cl, const std::vector<uint64_t>& hints) = 0;
    // The end of a part: the IDs of what it had to show. For output() these are the clauses of the output
    virtual void shown(const std::vector<uint64_t>& ids) = 0;

    // Between output() and input(). var is the next new variable
    virtual void define_and(int var, const std::vector<int>& lits) = 0;
    virtual void define(int var, int lit) = 0;

    // False if something could not be written
    [[nodiscard]] virtual bool finish() = 0;
};

// spec-certify.md
class TextFormat final : public ProofFormat {
public:
    explicit TextFormat(const std::string& fname);
    void change_projection(const std::set<int>& small, const std::set<int>& big, const std::set<int>& to) override;
    void flip(const Clauses& classes) override;
    void output() override { kind = 'o'; }
    void input() override { kind = 'i'; }
    void step(uint64_t id, const std::vector<int>& cl, const std::vector<uint64_t>& hints) override;
    void shown(const std::vector<uint64_t>& ids) override;
    void define_and(int var, const std::vector<int>& lits) override;
    void define(int var, int lit) override;
    [[nodiscard]] bool finish() override;

private:
    void flush();
    std::ofstream f;
    std::string out = "arjun 1\n";
    char kind = 0;
};

// Calls of the functions of the libraries "arjun" and "simplify" in github.com/chris-ai1/model-counting-proof-language
class UniCertFormat final : public ProofFormat {
public:
    // in: the clauses of the input, proj: its projection
    UniCertFormat(ArjunNS::Arjun::UniCert& cert, int nvars, const Clauses& in, const std::set<int>& proj);
    void change_projection(const std::set<int>& small, const std::set<int>& big, const std::set<int>& to) override;
    void flip(const Clauses& classes) override;
    void output() override;
    void input() override;
    void step(uint64_t id, const std::vector<int>& cl, const std::vector<uint64_t>& hints) override;
    void shown(const std::vector<uint64_t>& ids) override;
    void define_and(int var, const std::vector<int>& lits) override;
    void define(int var, int lit) override;
    [[nodiscard]] bool finish() override;

private:
    using Address = int64_t;
    template<class... T> Address call(const char* fn, const T&... args);
    void arg(Address a);
    void arg(const std::string& value);
    static std::string ints(const std::vector<int64_t>& xs);
    static std::string bits(const std::set<int>& vars);
    void forget(std::initializer_list<Address> xs);
    void start(Address f);
    void learn();
    void then(Address reduced);
    void changed(Address reduced);
    void flush();

    ArjunNS::Arjun::UniCert& cert;
    const int nvars;
    const Clauses& in;
    std::set<int> proj;
    std::string out;

    enum class Part { change, flip, output, input } part = Part::output;
    bool was_output = false;
    Address problem = 0;                 // the input, then the output
    Address total = -1;                  // compares the counts of the input and of problem
    Address implied = -1;                // of the current part, with the clauses so far
    std::string steps;                   // those that are not written yet
    Address formula = -1, copies = -1;
    std::string small, big;
    std::set<int> to;
    std::vector<int> group;              // by variable, for flip()
    Address output_problem = -1, to_output = -1, to_defs = -1, with_defs = -1;
    std::string defs;
    int last_var;
};

}
