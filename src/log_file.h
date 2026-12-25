/*
 Arjun

 Copyright (c) 2020, Mate Soos and Kuldeep S. Meel. All rights reserved.

 SPDX-License-Identifier: MIT
 */

#pragma once

#include "arjun.h"
#include "cms_log.h"

#include <algorithm>
#include <cryptominisat5/cryptominisat.h>
#include <cstdio>
#include <memory>
#include <set>
#include <string>
#include <vector>

namespace ArjunInt {

// The CMS of `develop` has no such log
template<class S> constexpr bool can_log = requires(S& s, FILE* f) { s.set_xlrup_del_reasons(f, true); s.stop_xlrup(); };

// The log of one solver, for write_certificate()
class LogFile {
public:
    // log_list: a list of _logs. Nothing is done if there is none
    LogFile(const std::shared_ptr<CertifyLogs>& _logs, std::vector<CertifyLogs::Log> CertifyLogs::* log_list, const ArjunNS::SimplifiedCNF& cnf) :
            logs(_logs), list(log_list) {
        if (!logs || !can_log<CMSat::SATSolver>) return;
        log.fname = logs->prefix + ".cms" + std::to_string(logs->minimize.size() + logs->logs.size());
        file = fopen(log.fname.c_str(), "wb");
        if (!file) return;
        // of those that are equal, the one that the proof has: see Output::add_classes()
        const auto proj = cnf.get_orig_sampl_vars_set() ? cnf.get_orig_sampl_vars() : std::set<uint32_t>();
        log.orig.resize(cnf.nVars(), 0);
        for (const auto& [v, eq] : cnf.get_new_to_orig_var_list()) {
            if (v >= cnf.nVars()) continue;
            const CMSat::Lit l = *std::min_element(eq.begin(), eq.end(), [&](const CMSat::Lit a, const CMSat::Lit b) {
                const bool pa = proj.count(a.var()), pb = proj.count(b.var());
                return pa != pb ? pa : a < b; });
            log.orig[v] = l.sign() ? -(int)l.var() - 1 : (int)l.var() + 1;
        }
    }
    ~LogFile() { if (file) { fclose(file); remove(log.fname.c_str()); } }
    LogFile(const LogFile&) = delete;
    LogFile& operator=(const LogFile&) = delete;

    // solver is still empty
    template<class S> void start(S& solver, const size_t num_cls) {
        if constexpr (can_log<S>) if (file) {
            solver.set_xlrup_del_reasons(file, true);
            solver.reserve_input_clause_ids(num_cls);
        }
    }
    template<class S> void stop(S& solver) {
        if constexpr (can_log<S>) if (file) {
            solver.stop_xlrup();
            const bool written = !ferror(file);
            if (fclose(file) == 0 && written) ((*logs).*list).push_back(std::move(log));
            else remove(log.fname.c_str());
            file = nullptr;
        }
    }

private:
    std::shared_ptr<CertifyLogs> logs;
    std::vector<CertifyLogs::Log> CertifyLogs::* list;
    CertifyLogs::Log log;
    FILE* file = nullptr;
};

}
