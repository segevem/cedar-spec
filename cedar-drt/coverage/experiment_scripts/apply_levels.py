#!/usr/bin/env python3
"""Recompute the stacked coverage levels L0..L3 of a finished run with other masks, without a replay.

`coverage_analyze.py` writes, per rep, `coverage/rep_NN_lines.json.gz`: the covered lines of the scope S
and of every candidate line after each replay range. The levels (scope_masks.py) are a function of that
set and of the masks, so once `falsify_masks.py` has made the falsified masks they are recomputed here
and written back into

  <arm>/coverage/rep_NN_over_time.json    covered_lines_L0..L3, removed_<feature> (per range)
  <arm>/analyze/rep_NN.json               source_lines_L0..L3, source_removed_<feature> (final)
  coverage_compare.json                   approaches[arm].union_lines (levels of the union over reps)
  masks_applied.json                      the scope and mask sizes, and per arm the final numbers

The headline (`covered_lines`) and `covered_lines_all` are not touched.

Usage: apply_levels.py --root <OUT> --scope <scope.tsv> --mask-dir <dir with M_<f>.falsified.tsv> [--reps N]
(or the COVERAGE_SCOPE_FILE / COVERAGE_MASK_DIR environment, as the other scripts).
"""
import argparse
import gzip
import json
import os
import sys

import numpy as np

import rundata as D
import scope_masks as SM


def load_lines(root, arm, rep):
    """[(corpus_idx, {(file, line)})] from the rep's lines file (DataError if it is missing)."""
    p = os.path.join(root, arm, "coverage", f"rep_{rep:02d}_lines.json.gz")
    if not os.path.isfile(p):
        raise D.DataError(f"missing {p} (coverage_analyze.py with COVERAGE_SCOPE_FILE writes it)")
    with gzip.open(p, "rt") as f:
        doc = json.load(f)
    files = doc["files"]
    return [(r["corpus_idx"], {(files[fi], ln) for fi, ln in r["cov"]}) for r in doc["ranges"]]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True)
    ap.add_argument("--reps", type=int, default=None)
    ap.add_argument("--scope", default=None)
    ap.add_argument("--mask-dir", default=None)
    a = ap.parse_args()
    env = dict(os.environ)
    if a.scope:
        env["COVERAGE_SCOPE_FILE"] = a.scope
    if a.mask_dir:
        env["COVERAGE_MASK_DIR"] = a.mask_dir
    F = SM.Filters.from_env(env)
    if not F.scoped:
        sys.exit("ERROR: no scope (--scope or COVERAGE_SCOPE_FILE)")
    man = D.manifest(a.root)
    reps = a.reps if a.reps is not None else (man or {}).get("reps", 1)
    arms = D.arm_names(a.root)
    doc = {"sizes": F.sizes(), "arms": {}}
    unions = {}
    for arm in arms:
        bad = D.invalid_reps(a.root, arm)
        finals, union = [], set()
        for rep in range(reps):
            if rep in bad:
                continue
            try:
                ranges = load_lines(a.root, arm, rep)
            except D.DataError as e:
                sys.exit(f"ERROR: {e}")
            p = os.path.join(a.root, arm, "coverage", f"rep_{rep:02d}_over_time.json")
            series = D.load_json(p)
            if len(series) != len(ranges):
                sys.exit(f"ERROR: {p} has {len(series)} points but its lines file {len(ranges)} ranges")
            last = None
            for pt, (idx, cov) in zip(series, ranges):
                if pt["corpus_idx"] != idx:
                    sys.exit(f"ERROR: {p}: corpus_idx {pt['corpus_idx']} != lines file {idx}")
                c = F.counts(cov)
                for i in range(4):
                    pt[f"covered_lines_L{i}"] = c[f"L{i}"]
                for ft, v in c["removed"].items():
                    pt[f"removed_{ft}"] = v
                if c["headline"] != pt["covered_lines"] and "covered_lines_all" in pt:
                    sys.exit(f"ERROR: {p}: headline {pt['covered_lines']} != recomputed {c['headline']} "
                             f"(was the replay run with the same scope file?)")
                last = (c, cov)
            with open(p, "w") as f:
                json.dump(series, f, indent=2)
            c, cov = last
            ap_ = os.path.join(a.root, arm, "analyze", f"rep_{rep:02d}.json")
            if os.path.isfile(ap_):
                rec = D.load_json(ap_)
                for i in range(4):
                    rec[f"source_lines_L{i}"] = c[f"L{i}"]
                for ft, v in c["removed"].items():
                    rec[f"source_removed_{ft}"] = v
                with open(ap_, "w") as f:
                    json.dump(rec, f, indent=2)
            finals.append({"rep": rep, **{f"L{i}": c[f"L{i}"] for i in range(4)}, "removed": c["removed"],
                           "headline": c["headline"]})
            union |= cov
        unions[arm] = F.counts(union) if finals else None
        doc["arms"][arm] = {"reps": finals, "union": unions[arm],
                            "median": {k: float(np.median([r[k] for r in finals]))
                                       for k in ("headline", "L0", "L1", "L2", "L3")} if finals else None}
    cp = os.path.join(a.root, "coverage_compare.json")
    if os.path.isfile(cp):
        cc = D.load_json(cp)
        for arm, c in unions.items():
            if c and arm in cc.get("approaches", {}):
                u = cc["approaches"][arm].setdefault("union_lines", {})
                for i in range(4):
                    u[f"covered_lines_L{i}"] = c[f"L{i}"]
                for ft, v in c["removed"].items():
                    u[f"removed_{ft}"] = v
        with open(cp, "w") as f:
            json.dump(cc, f, indent=2)
    with open(os.path.join(a.root, "masks_applied.json"), "w") as f:
        json.dump(doc, f, indent=2)
    print("levels written; masks:", json.dumps({k: v.get("mask_in_scope_files") for k, v in F.sizes()["masks"].items()}))
    print("wrote", os.path.join(a.root, "masks_applied.json"))


if __name__ == "__main__":
    main()
