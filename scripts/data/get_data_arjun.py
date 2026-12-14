#!/usr/bin/python3

import os
import glob
import json
import re
import sqlite3
import argparse


def strip_ansi(text):
    ansi_escape = re.compile(r'\x1B(?:[@-Z\\-_]|\[[0-?]*[ -/]*[@-~])')
    return ansi_escape.sub('', text)


# any "start <label> [get-var-types]"; the raw label is stored as the stage
STAGE_RE = re.compile(r'^c o start (\w+) \[get-var-types\]')


def find_arjun_time(fname):
    mem_out = 0
    solved = False
    # last_stage: last stage entered; last_stage_done: last stage completed.
    last_stage = None
    last_stage_done = None
    arjun_sha1 = None
    sbva_sha1 = None
    cms_sha1 = None
    cadical_sha1 = None
    cadiback_sha1 = None

    input_vars = None
    start_to_define_vars = None
    orig_total_vars = None

    puura_time = None
    puura_defined = None

    extend_time = None
    extend_defined = None

    backward_time = None
    backward_defined = None

    cegr_repair_time = None
    cegr_time = None
    repairs = None
    repairs_per_sec = None
    cegr_defined = None
    # cegr may run several strategies in sequence; each resets its rep
    # counter. We accumulate across strategies into `repairs`, using
    # `current_strategy_rep` to hold the in-flight count until the strategy
    # finishes ("Reached max repairs" or "[cegr] Done.") or the run dies.
    current_strategy_rep = 0

    arjun_time = None

    # parsing these:
    # c o [puura] Done. final vars: 1868 final cls: 5184 defined: 1642 still to-define: 1654 T: 0.77
    # c o [extend] Done. extend_synth  defined: 834 still to-define: 820 T: 0.38
    # c o [backward] Done. backward_round_synth finished  TR: 158 UN: 0 FA: 662 defined: 662 still to-define: 158 T: 0.73
    # c o [cegr] Done.  sampl T: 3.72 train T: 44.99 repair T: 0.71 repairs: 75 repair failed: 0 defined: 158 still to-define: 0 T: 51.05

    with open(fname, "r") as f:
        for line in f:
            line = strip_ansi(line.strip())

            # std::bad_alloc throws from C++ new; picosat prints its own
            # "out of memory" message before aborting. Both are OOM.
            if "bad_alloc" in line or "out of memory" in line:
                mem_out = 1
            elif line.startswith("c o [arjun] All done."):
                solved = True

            m = STAGE_RE.match(line)
            if m and m.group(1) != "do_synthesis":
                stage = m.group(1)
                # a new stage starting means the previous one finished
                if last_stage is not None and stage != last_stage:
                    last_stage_done = last_stage
                last_stage = stage

            # c o Arjun SHA1: 8bc2e1402ab782c8ab62aa4d5ffe40eb317691a1
            if arjun_sha1 is None and "c o Arjun SHA1:" in line:
                match = re.search(r'Arjun SHA1:\s*(\w+)', line)
                if match:
                    arjun_sha1 = match.group(1)

            # c o SBVA SHA1: a4d115e1217c40a95bb06bd642aca40d2cee465e
            if sbva_sha1 is None and "c o SBVA SHA1:" in line:
                match = re.search(r'SBVA SHA1:\s*(\w+)', line)
                if match:
                    sbva_sha1 = match.group(1)

            # c o CMS SHA1: 236c4df4ce86ad3869158f96e0bd0e2ee1bd2ee3
            if cms_sha1 is None and "c o CMS SHA1:" in line:
                match = re.search(r'CMS SHA1:\s*(\w+)', line)
                if match:
                    cms_sha1 = match.group(1)
            if cadical_sha1 is None and "c o CaDiCaL SHA1:" in line:
                match = re.search(r'CaDiCaL SHA1:\s*(\w+)', line)
                if match:
                    cadical_sha1 = match.group(1)
            if cadiback_sha1 is None and "c o CadiBack SHA1:" in line:
                match = re.search(r'CadiBack SHA1:\s*(\w+)', line)
                if match:
                    cadiback_sha1 = match.group(1)

            if "start do_synthesis" in line:
                if input_vars is None and "[get-var-types] Num input vars:" in line:
                    match = re.search(r'Num input vars:\s*(\d+)', line)
                    if match:
                        input_vars = int(match.group(1))

                if start_to_define_vars is None and "[get-var-types] Num to-define vars:" in line:
                    match = re.search(r'Num to-define vars:\s*(\d+)', line)
                    if match:
                        start_to_define_vars = int(match.group(1))

                if orig_total_vars is None and "[get-var-types] Total vars in ORIG CNF:" in line:
                    match = re.search(r'Total vars in ORIG CNF:\s*(\d+)', line)
                    if match:
                        orig_total_vars = int(match.group(1))

            # c o [puura] Done. final vars: 1868 final cls: 5184 defined: 1642 still to-define: 1654 T: 0.77
            if puura_time is None and "c o [puura] Done." in line:
                match = re.search(r'defined:\s*(\d+)', line)
                if match:
                    puura_defined = int(match.group(1))
                match = re.search(r'T:\s*([\d.]+)', line)
                if match:
                    puura_time = float(match.group(1))

            # c o [extend] Done. extend_synth  defined: 834 still to-define: 820 T: 0.38
            if extend_time is None and "c o [extend] Done." in line:
                match = re.search(r'defined:\s*(\d+)', line)
                if match:
                    extend_defined = int(match.group(1))
                match = re.search(r'T:\s*([\d.]+)', line)
                if match:
                    extend_time = float(match.group(1))

            # c o [backward] Done. backward_round_synth finished  TR: 158 UN: 0 FA: 662 defined: 662 still to-define: 158 T: 0.73
            if backward_time is None and "c o [backward] Done." in line:
                match = re.search(r'defined:\s*(\d+)', line)
                if match:
                    backward_defined = int(match.group(1))
                match = re.search(r'T:\s*([\d.]+)', line)
                if match:
                    backward_time = float(match.group(1))

            # c o [cegr] rep:   1319   loops:   1319   avg rep/loop:  1.0   ...   T:    1.83   rep/s: 718.8093
            # Progress line. Tail may carry "Reached max repairs" (strategy
            if "c o [cegr] rep:" in line:
                if repairs is None:
                    repairs = 0
                match = re.search(r'T:\s*([\d.]+)', line)
                if match:
                    cegr_time = float(match.group(1))
                match = re.search(r'rep:\s*(\d+)', line)
                if match:
                    current_strategy_rep = int(match.group(1))
                match = re.search(r'rep/s:\s*([\d.]+)', line)
                if match:
                    repairs_per_sec = float(match.group(1))
                if "Reached max repairs" in line:
                    repairs += current_strategy_rep
                    current_strategy_rep = 0

            # c o [cegr] Done.  sampl T: 3.72 train T: 44.99 repair T: 0.71 repairs: 75 repair failed: 0 defined: 158 still to-define: 0 T: 51.05
            if "c o [cegr] " in line and "DONE" in line:
                if repairs is None:
                    repairs = 0
                match = re.search(r'T:\s*([\d.]+)', line)
                if match:
                    cegr_time = float(match.group(1))
                match = re.search(r'rep:\s*(\d+)', line)
                if match:
                    current_strategy_rep = int(match.group(1))
                match = re.search(r'rep/s:\s*([\d.]+)', line)
                if match:
                    repairs_per_sec = float(match.group(1))

            # c o [arjun] All done. T: 53.52
            if arjun_time is None and "c o [arjun] All done." in line:
                match = re.search(r'T:\s*([\d.]+)', line)
                if match:
                    arjun_time = float(match.group(1))

    # Run died mid-strategy (no "Reached max repairs" or Done. terminator):
    # credit the last progress reading to the accumulated total.
    if repairs is not None:
        repairs += current_strategy_rep

    # solved => the final stage entered also completed
    if solved:
        last_stage_done = last_stage

    return {
        "arjun_sha1": arjun_sha1,
        "sbva_sha1": sbva_sha1,
        "cms_sha1": cms_sha1,
        "cadical_sha1": cadical_sha1,
        "cadiback_sha1": cadiback_sha1,
        "input_vars": input_vars,
        "start_to_define_vars": start_to_define_vars,
        "orig_total_vars": orig_total_vars,
        "puura_time": puura_time,
        "puura_defined": puura_defined,
        "extend_time": extend_time,
        "extend_defined": extend_defined,
        "backward_time": backward_time,
        "backward_defined": backward_defined,
        "cegr_repair_time": cegr_repair_time,
        "cegr_time": cegr_time,
        "repairs": repairs,
        "repairs_per_sec": repairs_per_sec,
        "cegr_defined": cegr_defined,
        "arjun_time": arjun_time,
        "last_stage": last_stage,
        "last_stage_done": last_stage_done,
        "mem_out": mem_out,
        "solved": solved,
    }


def find_cadet_time(fname):
    # CADET .out_cadet files are nearly empty. Presence of a bare "SAT" line
    # is the only signal that the synthesis instance was solved; "UNSAT",
    # empty output, and crashes all count as not solved.
    solved = False
    with open(fname, "r") as f:
        for line in f:
            if strip_ansi(line.strip()) == "SAT":
                solved = True
                break
    return {
        "solved": solved,
        "mem_out": 0,
    }


MEM_OUT_RE = re.compile(
    r"bad_alloc|out of memory|OutOfMemoryException|memory allocation of"
    r"|realloc failed|memory manager can't handle the load"
    r"|while reallocating clause space")


def has_mem_out(fname):
    with open(fname, "r", errors="replace") as f:
        return any(MEM_OUT_RE.search(line) for line in f)


def tool_of(cmd):
    name = os.path.basename(cmd.split()[0])
    return "arjun" if name.startswith("arjun") else name


def clean_cmd(cmd):
    cmd = re.sub(r'^\./', '', cmd)
    cmd = re.sub(r'^arjun\S*', 'arjun', cmd)
    cmd = re.sub(r' --verb \S+', '', cmd)
    return re.sub(r' %[io]', '', cmd).strip()


# What gave arjun's verdict: the Nth covering run, CEGR's functions, or
# neither (simplification)
def arjun_decided_by(fname):
    with open(fname, "r", errors="replace") as f:
        txt = f.read()
    covers = re.findall(r"\[cover\] (all X covered|gave up|X with no Y)", txt)
    if covers and covers[-1] != "gave up" and "[cegr]" not in txt[txt.rindex("[cover] " + covers[-1]):]:
        return "cover%d-%s" % (len(covers), "covered" if covers[-1] == "all X covered" else "cex")
    return "cegr" if "[cegr]" in txt else "simplification"


COVER_RUNS = ("orig", "simp", "late", "long")
STAGE_DONE = re.compile(r"\[(puura|autarky|synth-extend|backward SYNTH|unate_def)\] Done\..*still to-define: (\d+)")
STAGE_NAME = {"synth-extend": "extend", "backward SYNTH": "backward"}
STRAT = re.compile(r"Running (?:Cegr )?strategy (\d+/\d+) -- (\S+)")


# What defined the last to-define var of a finished --synth run:
# a pass (puura, autarky, extend, backward, unate_def), cover-<run>,
# brute_force, or "cegr <i>/<n> <strategy>" / "cover-long <i>/<n>" of --cstrategy
def arjun_solved_by(fname):
    run = "orig"
    by = strat = None
    with open(fname, "r", errors="replace") as f:
        for line in f:
            line = strip_ansi(line)
            run = cover_run_step(run, line)
            m = STAGE_DONE.search(line)
            if m and m.group(2) == "0" and by is None:
                by = STAGE_NAME.get(m.group(1), m.group(1))
            elif "[arjun] solved by covering" in line and by is None:
                by = "cover-" + run if run != "long" else "cover-long " + strat[0]
            elif "[brute_force_synth] done" in line and by is None:
                by = "brute_force"
            m = STRAT.search(line)
            if m and by is None:
                strat = m.groups()
            if line.startswith("c o [arjun] All done."):
                return by or ("cegr %s %s" % strat if strat else "unknown")
    return None
# ticks(M) is followed by x/y/y-def (older binaries) or abs/f/deep: their sum
COVER_FIN = re.compile(r"\[cover\] (all X covered|gave up|X with no Y) rounds: (\d+).*"
                       r"ticks\(M\)(.*?) confl .* T: ([0-9.]+) \(")
COVER_LATE = re.compile(r"start (find_autarkies|extend_synth|backward_round_synth|do_unate_def) ")


# The 2QBF covering runs of do_synth_2qbf(), told apart by what the log prints
# between them; a run split into components has a [cover] line per component
def cover_run_step(run, line):
    if "[2qbf-puura]" in line or (run == "orig" and "[puura] Done." in line):
        return "simp"
    if run == "simp" and COVER_LATE.search(line):
        return "late"
    if "Running strategy" in line and "cover(" in line:
        return "long"
    if "Running Cegr strategy" in line and run == "long":
        return None
    return run


def arjun_cover_runs(fname):
    ret = {}
    run = "orig"
    with open(fname, "r", errors="replace") as f:
        for line in f:
            run = cover_run_step(run, line)
            m = COVER_FIN.search(line)
            if not m or run is None:
                continue
            res = {"all X covered": "covered", "X with no Y": "cex", "gave up": "gaveup"}[m.group(1)]
            p = "cover_" + run
            ret[p + "_t"] = ret.get(p + "_t", 0) + float(m.group(4))
            ret[p + "_ticks"] = ret.get(p + "_ticks", 0) + sum(map(float, re.findall(r"[0-9.]+", m.group(3))))
            ret[p + "_rounds"] = ret.get(p + "_rounds", 0) + int(m.group(2))
            if res != "gaveup" or p + "_res" not in ret:
                ret[p + "_res"] = res
    return ret


DEF_STEPS = ("iter1-0", "iter1-1", "backbone", "oracle", "iter2-0", "iter2-1", "final-bve",
             "puura", "cover-simp", "autarky", "extend", "backward", "unate_def",
             "cover-late", "brute_force", "cegr", "cover-long")
PUURA_STAGE = re.compile(r"\[puura-stage\] (\S+) .*to-define-left: *(\d+)/")


def def_col(step, what="left"):
    return what + "_" + step.replace("-", "_")


STEP_T = re.compile(r"\bT: *([0-9.]+)")
AIG_RW_T = re.compile(r"\[aig-rw\] T: *([0-9.]+)")


# --synth: to-define vars left after each step (NULL: it did not run), and its
# time. Covering, brute force and a CEGR strategy define all or nothing;
# cegr/cover-long are the --cstrategy ones. A killed step has no time
def arjun_def_steps(fname):
    ret = {}
    run = "orig"
    left = None
    stages_t = 0.0
    cegr_t = None

    def add_t(step, t):
        ret[def_col(step, "t")] = ret.get(def_col(step, "t"), 0.0) + t

    with open(fname, "r", errors="replace") as f:
        for line in f:
            line = strip_ansi(line)
            run = cover_run_step(run, line)
            m = AIG_RW_T.search(line)
            if m:
                ret["t_aig_rw"] = ret.get("t_aig_rw", 0.0) + float(m.group(1))
                continue
            if "Running" in line and "strategy" in line and cegr_t is not None:
                add_t("cegr", cegr_t)
                cegr_t = None
            m = PUURA_STAGE.search(line)
            if m and m.group(1) in DEF_STEPS:
                left = ret[def_col(m.group(1))] = int(m.group(2))
                t = float(STEP_T.search(line).group(1))
                stages_t += t
                add_t(m.group(1), t)
                continue
            m = STAGE_DONE.search(line)
            if m:
                step = STAGE_NAME.get(m.group(1), m.group(1))
                left = ret[def_col(step)] = int(m.group(2))
                t = float(STEP_T.search(line).group(1))
                add_t(step, max(t - stages_t, 0.0) if step == "puura" else t)
                continue
            if left is None:
                continue
            if "Running Cegr strategy" in line:
                cegr_t = 0.0
            elif cegr_t is not None:
                m = CEGR_T.search(line)
                if m:
                    cegr_t = max(cegr_t, float(m.group(1)))
            if "[brute_force_synth] minim shrank" in line or "[brute_force_synth] done —" in line:
                add_t("brute_force", float(STEP_T.search(line).group(1)))
            step = None
            m = COVER_FIN.search(line)
            if m and run in ("simp", "late", "long"):
                step = "cover-" + run
                add_t(step, float(m.group(4)))
            elif "[brute_force_synth] partition:" in line:
                step = "brute_force"
            elif "Running Cegr strategy" in line:
                step = "cegr"
            if step:
                ret.setdefault(def_col(step), left)
                ret.setdefault(def_col(step, "t"), 0.0)
            elif "[arjun] solved by covering" in line and run in ("simp", "late", "long"):
                left = ret[def_col("cover-" + run)] = 0
            elif "[brute_force_synth] done —" in line:
                left = ret[def_col("brute_force")] = 0
            elif line.startswith("c o [arjun] All done."):
                if cegr_t is not None:
                    add_t("cegr", cegr_t)
                    cegr_t = None
                if left:
                    ret[def_col("cegr")] = left = 0
    return ret


CEGR_T = re.compile(r"\[cegr\].* T: *([0-9.]+)")
CEGR_REP = re.compile(r"\[cegr\] rep: *(\d+)")


# --synth CEGR strategies, as JSON [{i, n, name, res, t, rep}]: res is
# solved/gaveup (the next strategy ran)/killed (timeout or memout), t is the
# largest T of its [cegr] lines, which restart at every strategy
def arjun_cegr_runs(fname):
    runs = []
    with open(fname, "r", errors="replace") as f:
        for line in f:
            line = strip_ansi(line)
            m = STRAT.search(line)
            if m:
                if runs and runs[-1]["res"] == "killed":
                    runs[-1]["res"] = "gaveup"
                i, n = m.group(1).split("/")
                runs.append({"i": int(i), "n": int(n), "name": m.group(2), "res": "killed",
                             "t": 0.0, "rep": 0, "cegr": "Cegr" in line})
                continue
            if not runs:
                continue
            if line.startswith("c o [arjun] All done."):
                runs[-1]["res"] = "solved"
                break
            m = CEGR_T.search(line)
            if m:
                runs[-1]["t"] = max(runs[-1]["t"], float(m.group(1)))
            m = CEGR_REP.search(line)
            if m:
                runs[-1]["rep"] = int(m.group(1))
    runs = [{k: v for k, v in r.items() if k != "cegr"} for r in runs if r["cegr"]]
    return json.dumps(runs) if runs else None


# One 2QBF run (creator_2qbf.sh) is a preprocessor and a solver, each with its
# own log and time file; .out_res has the commands and the RESULT line.
def finalize_2qbf(entry):
    parts = entry.pop("_2qbf")
    if "out_res" not in parts:
        return
    with open(parts["out_res"], "r") as f:
        lines = f.read().splitlines()
    pre = lines[0][len("pre: "):]
    solver = lines[1][len("solver: "):]
    res = [l for l in lines if l.startswith("RESULT")]
    if not res:
        return
    res = dict(x.split("=") for x in res[0].split()[1:])
    has_pre = pre != "none"

    names = []
    if has_pre:
        names.append("arjun-pre" if tool_of(pre) == "arjun" else tool_of(pre))
    names.append("arjun-2qbf" if tool_of(solver) == "arjun" else tool_of(solver))
    entry["solver"] = "+".join(names)
    entry["timeout_call"] = " + ".join(clean_cmd(c) for c in ([pre] if has_pre else []) + [solver])

    tos = [timeout_parse(parts[k]) for k in ("timeout_pre", "timeout_solve") if k in parts]
    entry["timeout_call_full"] = " ; ".join(t["timeout_call_full"] for t in tos)
    entry["timeout_mem"] = max((t["timeout_mem"] for t in tos), default=None)
    entry["page_faults"] = sum(t["page_faults"] or 0 for t in tos)
    entry["signal"] = tos[-1]["signal"] if tos else 0

    total = int(res["total_ms"]) / 1000
    entry["verdict"] = res["verdict"] if res["verdict"] != "UNKNOWN" else None
    entry["res_by"] = res["by"]
    entry["pre_time"] = int(res["pre_ms"]) / 1000 if has_pre else None
    entry["timeout_t_nonnull"] = total
    entry["timeout_t"] = total if entry["verdict"] else None

    arjun_log = "out_pre" if has_pre and tool_of(pre) == "arjun" else \
        "out_solve" if tool_of(solver) == "arjun" else None
    if arjun_log in parts:
        data = find_arjun_time(parts[arjun_log])
        entry.update({k: v for k, v in data.items() if k not in ("solved", "mem_out")})
        if arjun_log == "out_solve":
            entry.update(arjun_cover_runs(parts[arjun_log]))
        if entry["verdict"] and res["by"] == ("pre" if arjun_log == "out_pre" else "solver"):
            entry["decided_by"] = arjun_decided_by(parts[arjun_log])
    entry["mem_out"] = int(any(has_mem_out(parts[k]) for k in ("out_pre", "out_solve") if k in parts))


# test-synth -u of the functions a run wrote: ok, wrong, or unknown (e.g. timed out)
def verify_result(fname):
    with open(fname, "r", errors="replace") as f:
        for line in f:
            if "SUCCESS: AIGs are verified CORRECT" in line or "No AIG-defined variables found" in line \
                    or "Original CNF is UNSAT" in line:
                return "ok"
            if "AIGs are INCORRECT" in line or line.startswith("ERROR") or "ASSERTION FAILURE" in line:
                return "wrong"
    return "unknown"


# final AIG size, and the largest one seen along the way (rewriter inputs, restart guesses)
def aig_sizes(fname):
    out = None
    ands = None
    peak = None
    with open(fname, "r", errors="replace") as f:
        for line in f:
            m = re.search(r'\[aig-io\] Writing (\d+) AIG nodes(?: \((\d+) AND\))?', line)
            if m:
                out = int(m.group(1))
                ands = int(m.group(2)) if m.group(2) else None
            m = re.search(r'AIG simplify: before (\d+)k nodes', line)
            n = int(m.group(1)) * 1000 if m else None
            m = re.search(r'\[aig-rw\] .*n:(\d+)->', line) or \
                re.search(r'guess AIGs compacted: (\d+) ->', line)
            if m:
                n = int(m.group(1))
            if n is not None and (peak is None or n > peak):
                peak = n
    return {"out_aig_nodes": out, "out_aig_ands": ands, "aig_peak_nodes": peak}


def timeout_parse(fname):
    t = None
    signal = None
    mem = None
    call_full = None
    page_faults = None

    with open(fname, "r") as f:
        for line in f:
            line = line.strip()
            if "Command terminated by signal" in line:
                signal = int(line.split()[4])
            if "Minor (reclaiming a frame) page faults:" in line:
                page_faults = int(line.split()[6])
            if "User time (seconds)" in line:
                t = float(line.split()[3])
            if "Maximum resident set size (kbytes)" in line:
                mem = float(line.split()[5]) / 1000  # convert to MB
            if "Command being timed" in line:
                # Line format: \tCommand being timed: "..."
                match = re.search(r'Command being timed: "(.+)"', line)
                if match:
                    call_full = match.group(1)

    assert call_full is not None, f"call_full not found in {fname}"
    assert mem is not None, f"mem not found in {fname}"
    assert t is not None, f"t not found in {fname}"

    if "./arjun" in call_full or "arjun_" in call_full:
        solver = "arjun"
    elif "/cadet" in call_full or "cadet_" in call_full:
        solver = "cadet"
    else:
        solver = None

    # Normalize the call for comparison purposes
    call = re.sub(r'arjun[^ ]* ', 'arjun ', call_full)
    call = re.sub(r'^\./doalarm -t real \d+ ', '', call)
    call = re.sub(r'^\./', '', call)
    call = re.sub(r'--verb \S+ ', '', call)
    call = call.strip()

    # User time as reported, kept regardless of signal (unlike timeout_t).
    timeout_t_nonnull = t

    # If the job was killed by signal, the recorded user time is not a valid solve time
    if signal is not None:
        t = None
    if signal is None:
        signal = 0

    return {
        "timeout_t": t,
        "timeout_t_nonnull": timeout_t_nonnull,
        "timeout_mem": mem,
        "timeout_call_full": call_full,
        "timeout_call": call,
        "solver": solver,
        "page_faults": page_faults,
        "signal": signal,
    }


def read_file(fname, files, existing=None):
    if ".csv" in fname:
        return

    parts = fname.split("/")
    if len(parts) < 2:
        print(f"Skipping unexpected path format: {fname}")
        return

    dirname = parts[0]
    if "competitors" in dirname:
        return

    # Strip the .out_<solver> / .timeout_<solver> suffix to get the benchmark
    # filename. Arjun outputs are *.cnf.gz.{out,timeout}_arjun and CADET
    # outputs are *.qdimacs.gz.{out,timeout}_cadet, so we can't rely on a
    # fixed extension being present.
    m = re.match(r'(.+)\.(out|timeout)_\w+$', parts[1])
    if not m:
        return
    basename = m.group(1)
    base = dirname + "/" + basename

    # Incremental: already in the DB from a previous run — skip before doing
    # the expensive file-content parse.
    if existing is not None and (dirname, basename) in existing:
        return

    if base not in files:
        files[base] = {}
    files[base]["dirname"] = dirname
    files[base]["fname"] = basename

    kind = parts[1][len(basename) + 1:]
    if kind in ("out_res", "out_pre", "out_solve", "timeout_pre", "timeout_solve"):
        files[base].setdefault("_2qbf", {})[kind] = fname
        return

    if ".timeout_" in fname:
        data = timeout_parse(fname)
        files[base].update(data)
        return

    if fname.endswith(".out_arjun"):
        files[base]["solver"] = "arjun"
        data = find_arjun_time(fname)
        # If arjun didn't solve it, don't record wall-clock time as a valid solve time
        if not data["solved"]:
            files[base]["timeout_t"] = None
        files[base].update({k: v for k, v in data.items() if k != "solved"})
        files[base].update(arjun_cover_runs(fname))
        files[base]["solved_by"] = arjun_solved_by(fname)
        files[base]["cegr_runs"] = arjun_cegr_runs(fname)
        files[base].update(arjun_def_steps(fname))
        files[base].update(aig_sizes(fname))
        return

    if fname.endswith(".out_verify"):
        files[base]["verified"] = verify_result(fname)
        return

    # aiger_to_verilog.py's line on CADET's certificate
    if fname.endswith(".out_aighdr"):
        with open(fname, "r", errors="replace") as f:
            m = re.search(r'c aiger M \d+ I \d+ O \d+ A (\d+)', f.read())
        if m:
            files[base]["out_aig_nodes"] = files[base]["out_aig_ands"] = int(m.group(1))
        return

    if fname.endswith(".out_cadet"):
        files[base]["solver"] = "cadet"
        data = find_cadet_time(fname)
        if not data["solved"]:
            files[base]["timeout_t"] = None
        files[base].update({k: v for k, v in data.items() if k != "solved"})
        return


COLUMNS = [
    ("solver",                  "TEXT"),
    ("dirname",                 "TEXT"),
    ("fname",                   "TEXT"),
    ("timeout_t",               "REAL"),
    ("timeout_t_nonnull",       "REAL"),
    ("timeout_mem",             "REAL"),
    ("timeout_call_full",       "TEXT"),
    ("timeout_call",            "TEXT"),
    ("page_faults",             "INTEGER"),
    ("signal",                  "INTEGER"),
    ("arjun_sha1",              "TEXT"),
    ("sbva_sha1",               "TEXT"),
    ("cms_sha1",                "TEXT"),
    ("cadical_sha1",            "TEXT"),
    ("cadiback_sha1",           "TEXT"),
    ("input_vars",              "INTEGER"),
    ("start_to_define_vars",    "INTEGER"),
    ("orig_total_vars",         "INTEGER"),
    ("puura_time",              "REAL"),
    ("puura_defined",           "INTEGER"),
    ("extend_time",             "REAL"),
    ("extend_defined",          "INTEGER"),
    ("backward_time",           "REAL"),
    ("backward_defined",        "INTEGER"),
    # ("cmsgen_sampling_time",    "REAL"),
    # ("cegr_sampling_time",   "REAL"),
    ("cegr_repair_time",        "REAL"),
    ("cegr_time",               "REAL"),
    ("repairs",                 "INTEGER"),
    # ("repairs_failed",          "INTEGER"),
    ("repairs_per_sec",         "REAL"),
    ("cegr_defined",            "INTEGER"),
    ("arjun_time",              "REAL"),
    ("last_stage",              "TEXT"),
    ("last_stage_done",         "TEXT"),
    ("mem_out",                 "INTEGER"),
    # 2QBF runs only: TRUE/FALSE, who ended the run (pre, solver, pre_failed,
    # no_time_left) and the preprocessor's wall-clock time
    ("verdict",                 "TEXT"),
    ("res_by",                  "TEXT"),
    ("pre_time",                "REAL"),
    # arjun's own verdicts: coverN-covered, coverN-cex, cegr, simplification
    ("decided_by",              "TEXT"),
    # --synth: what defined the last var, see arjun_solved_by()
    ("solved_by",               "TEXT"),
    ("verified",                "TEXT"),
    # out_aig_nodes: arjun's count has the leaves too, CADET's is AIGER's A. out_aig_ands: ANDs only
    ("out_aig_nodes",           "INTEGER"),
    ("out_aig_ands",            "INTEGER"),
    ("aig_peak_nodes",          "INTEGER"),
    # --synth: JSON of the CEGR strategies that ran, see arjun_cegr_runs()
    ("cegr_runs",               "TEXT"),
    # covering runs (orig, --2qbf only: orig clauses, simp: after Puura, late: after
    # the def passes, long: cover(ticks=N) of --cstrategy). NULL = did not run.
    # res: covered/cex/gaveup, ticks: x+y+y-def M ticks
] + [("cover_%s_%s" % (r, k), t) for r in COVER_RUNS
     for k, t in (("res", "TEXT"), ("t", "REAL"), ("ticks", "REAL"), ("rounds", "INTEGER"))
] + [(def_col(s), "INTEGER") for s in DEF_STEPS] + [(def_col(s, "t"), "REAL") for s in DEF_STEPS] + [("t_aig_rw", "REAL")]


def open_db(db_path, recreate):
    # recreate: drop any existing DB so only the files given on this run end
    # up in it. Otherwise we open (or create) the DB and append, skipping
    # benchmark entries already present.
    if recreate and os.path.exists(db_path):
        os.remove(db_path)
    conn = sqlite3.connect(db_path)
    col_defs = ", ".join(f"{name} {typ}" for name, typ in COLUMNS)
    conn.execute(f"CREATE TABLE IF NOT EXISTS arjun ({col_defs})")
    have = {row[1] for row in conn.execute("PRAGMA table_info(arjun)")}
    for name, typ in COLUMNS:
        if name not in have:
            conn.execute(f"ALTER TABLE arjun ADD COLUMN {name} {typ}")
    conn.commit()
    return conn


def get_existing_keys(conn):
    # (dirname, fname) pairs already parsed into the DB.
    return set(conn.execute("SELECT dirname, fname FROM arjun"))


def insert_rows(conn, files):
    col_names = [name for name, _ in COLUMNS]
    placeholders = ", ".join("?" for _ in COLUMNS)
    sql = f"INSERT INTO arjun ({', '.join(col_names)}) VALUES ({placeholders})"
    for _, f in files.items():
        if "solver" not in f:
            print(f"WARNING: solver not found for entry, skipping: {f}")
            continue
        row = [f.get(col) for col in col_names]
        conn.execute(sql, row)
    conn.commit()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Parse arjun output files into SQLite database")
    parser.add_argument("--files", default="out-synth-*/*cnf*",
                        help="Glob pattern for files to parse (e.g. 'out-synth-1286344-3/*')")
    parser.add_argument("--recreate", action="store_true",
                        help="Empty the database first and parse only the given files "
                             "(default: accumulate, skipping already-parsed entries)")
    parser.add_argument("--reparse", action="store_true",
                        help="Parse the directories of the given files again, replacing their entries")
    args = parser.parse_args()

    file_list = glob.glob(args.files)
    if not file_list:
        print(f"No files matched pattern: {args.files}")
        exit(1)
    print(f"Found {len(file_list)} files matching '{args.files}'")

    db_path = "data.sqlite3"
    conn = open_db(db_path, args.recreate)
    if args.reparse:
        for d in sorted({os.path.basename(os.path.dirname(f)) for f in file_list}):
            conn.execute("DELETE FROM arjun WHERE dirname = ?", (d,))
        conn.commit()
    existing = get_existing_keys(conn)
    if existing:
        print(f"Database already has {len(existing)} benchmark entries")

    files = {}
    for f in file_list:
        read_file(f, files, existing)
    for entry in files.values():
        if "_2qbf" in entry:
            finalize_2qbf(entry)

    print(f"Parsed {len(files)} new benchmark entries")

    insert_rows(conn, files)
    bad = conn.execute("""SELECT a.fname, a.dirname, b.dirname FROM arjun a JOIN arjun b ON a.fname = b.fname
        WHERE a.verdict = 'TRUE' AND b.verdict = 'FALSE'
        AND rtrim(a.dirname, '0123456789') = rtrim(b.dirname, '0123456789')""").fetchall()
    for fname, d_true, d_false in bad:
        print(f"ERROR: verdicts differ on {fname}: TRUE in {d_true}, FALSE in {d_false}")
    print(f"2QBF verdict disagreements between the runs of a job: {len(bad)}")
    conn.close()

    print(f"Database written to {db_path}")
