#!/usr/bin/env python3
"""The final coverage levels L0..L3 of a run from the kept final profdata files (no replay, no over-time).

For a run replayed before the scope existed (no `rep_NN_lines.json.gz`), or to spot-check the masks:
reads `<arm>/coverage/rep_NN_final.profdata` with the replay binary, takes its covered lines (IGNORE_REGEX of
the run's coverage_replay.json) and applies scope_masks.Filters. The binary must read the profdata back
exactly: a rep whose covered-line count differs from the recorded `covered_lines_all` (or `covered_lines`
of an old run) is an error.

Prints, per arm, the median over reps of headline / L0..L3 and the lines each mask removed, the union over
reps, and the masked lines the arm covers grouped by function (the spot check). Writes --out (json).

Usage: levels_from_final.py --root <OUT> --scope scope.tsv --mask-dir <dir> [--binary B] [--out f.json] [--top 15]
"""
import argparse
import collections
import json
import os
import sys

import numpy as np

import rundata as D


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True)
    ap.add_argument("--scope", required=True)
    ap.add_argument("--mask-dir", required=True, help="M_<feature>[.falsified].tsv, as COVERAGE_MASK_DIR")
    ap.add_argument("--binary", default=None)
    ap.add_argument("--reps", type=int, default=None)
    ap.add_argument("--out", default=None)
    ap.add_argument("--top", type=int, default=15)
    a = ap.parse_args()

    replay = D.load_json(os.path.join(a.root, "coverage_replay.json"))
    binary = a.binary or replay["binary"]
    os.environ["COVERAGE_IGNORE_REGEX"] = replay["ignore_regex"]
    os.environ["COVERAGE_EXCLUDE_LINES"] = ""
    os.environ.pop("COVERAGE_SCOPE_FILE", None)
    import coverage_analyze as CA
    import scope_masks as SM
    CA.PROFDATA, CA.LLVMCOV = CA.find_llvm_tools()
    F = SM.Filters.from_env(dict(os.environ, COVERAGE_SCOPE_FILE=a.scope, COVERAGE_MASK_DIR=a.mask_dir))
    # the function of every candidate line, for the spot check
    fn_of = {}
    for ft in SM.FEATURES:
        p = os.path.join(a.mask_dir, f"M_{ft}.tsv")
        if os.path.isfile(p):
            for f, ln, fun, why in SM.read_rows(p):
                fn_of.setdefault((ft, f, ln), (fun, why))

    man = D.manifest(a.root)
    reps = a.reps if a.reps is not None else man["reps"]
    doc = {"sizes": F.sizes(), "arms": {}}
    masked = collections.defaultdict(lambda: collections.defaultdict(set))   # feature -> (file,fun) -> {(line, arm)}
    for arm in D.arm_names(a.root):
        bad = D.invalid_reps(a.root, arm)
        rows, union = [], set()
        for rep in range(reps):
            p = os.path.join(a.root, arm, "coverage", f"rep_{rep:02d}_final.profdata")
            if rep in bad or not os.path.isfile(p):
                continue
            cov = {(SM.norm_path(f), ln) for f, ln in CA.raw_cov_set(p, binary)}
            last = D.load_json(os.path.join(a.root, arm, "coverage", f"rep_{rep:02d}_over_time.json"))[-1]
            # covered_lines_all is the unscoped count; a run from before the scope has it in covered_lines
            want = last.get("covered_lines_all", last["covered_lines"])
            if want != len(cov):
                sys.exit(f"ERROR: {arm} rep{rep:02d}: the profdata reads back {len(cov)} lines, the run recorded {want}")
            c = F.counts(cov)
            rows.append({"rep": rep, "all": c["all"], "headline": c["headline"], **{f"L{i}": c[f"L{i}"] for i in range(4)},
                         "removed": c["removed"]})
            union |= cov
        if not rows:
            continue
        cu = F.counts(union)
        # which masked lines does the arm cover (union over reps)
        cur = union & F.universe
        for ft in SM.FEATURES:
            m = F.masks.get(ft, set())
            for (f, ln) in cur & m:
                fun, why = fn_of.get((ft, f, ln), ("?", ""))
                masked[ft][(f, fun)].add((ln, arm))
        doc["arms"][arm] = {"reps": rows, "union": {k: cu[k] for k in ("all", "headline", "L0", "L1", "L2", "L3")},
                            "union_removed": cu["removed"],
                            "median": {k: float(np.median([r[k] for r in rows]))
                                       for k in ("all", "headline", "L0", "L1", "L2", "L3")}}
    sz = doc["sizes"]
    print(f"scope {sz['scope_lines']} lines / {sz['scope_files']} files; universe {sz['universe_lines']}; masks (in scope files): "
          + ", ".join(f"{k} {v['mask_in_scope_files']}/{v['candidates_in_scope_files']}" for k, v in sz["masks"].items()))
    print(f"{'arm':30s} {'n':>2s} {'all':>7s} {'headline':>8s} {'L0':>7s} {'L1':>7s} {'L2':>7s} {'L3':>7s}  removed ann/tmpl/err  (median over reps; union L0->L3)")
    for arm, d in doc["arms"].items():
        m = d["median"]
        rm = [np.median([r["removed"][ft] for r in d["reps"]]) for ft in SM.FEATURES]
        print(f"{arm:30s} {len(d['reps']):2d} {m['all']:7.0f} {m['headline']:8.0f} {m['L0']:7.0f} {m['L1']:7.0f} {m['L2']:7.0f} {m['L3']:7.0f}"
              f"  {rm[0]:.0f}/{rm[1]:.0f}/{rm[2]:.0f}   union {d['union']['L0']}->{d['union']['L3']}")
    out_masked = {}
    for ft in SM.FEATURES:
        items = sorted(masked[ft].items(), key=lambda kv: -len({l for l, _ in kv[1]}))
        out_masked[ft] = [{"file": f, "function": fun, "lines_covered": len({l for l, _ in v}),
                           "arms": sorted({x for _, x in v}), "example_lines": sorted({l for l, _ in v})[:6]}
                          for (f, fun), v in items]
        print(f"\nmasked lines covered by some arm, mask {ft} (top {a.top} functions of {len(items)}):")
        for e in out_masked[ft][:a.top]:
            print(f"  {e['lines_covered']:4d} lines  {e['file']}  {e['function']}  arms={','.join(e['arms'])}  e.g. {e['example_lines']}")
    doc["masked_covered"] = out_masked
    if a.out:
        with open(a.out, "w") as f:
            json.dump(doc, f, indent=1)
        print("\nwrote", a.out)


if __name__ == "__main__":
    main()
