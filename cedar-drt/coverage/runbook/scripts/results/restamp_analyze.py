#!/usr/bin/env python3
"""Re-stamp the coverage fields into <arm>/analyze/rep_NN.json from <arm>/coverage/rep_NN_over_time.json.

WHY. coverage_analyze.py ends its run by adding `source_lines_covered`, `source_lines_covered_all`,
`source_lines_L0..L3` and `source_removed_<feature>` to each rep's analyze/rep_NN.json (the k-path
analysis writes that file; the CI table reads the keys). If the k-path analysis finishes AFTER the
coverage pipeline stamped (or the pipeline stamped before the file existed: "WARNING: ... is missing;
the rep's coverage is not stamped into it"), the keys are lost, and bootstrap_ci.py then stops with
    ERROR: metric 'source_lines_covered' is missing from <arm>/analyze/rep_NN.json
so bootstrap_ci.json / bootstrap_ci.png are never produced. (This happened to both EC2 runs of
2026-12-18, where the analysis was started in parallel with the coverage pipeline.) This script puts the
fields back WITHOUT a replay; the values are those coverage_analyze.py stamps: the final point of the
rep's over-time series (headline = covered_lines).

Usage: restamp_analyze.py --root RESULTS_DIR [--reps N] [--dry-run]
Needs analyze/rep_NN.json (k-path analysis finished) and coverage/rep_NN_over_time.json for the same rep.
Reps that failed the integrity gate (no over-time file) are left alone. Idempotent.
"""
import argparse
import glob
import json
import os
import sys


def final_point(doc):
    pts = doc if isinstance(doc, list) else (doc.get("points") or doc.get("data") or [])
    return pts[-1] if pts else None


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", required=True)
    ap.add_argument("--reps", type=int, default=None)
    ap.add_argument("--dry-run", action="store_true")
    a = ap.parse_args()
    changed = skipped = 0
    for ap_ in sorted(glob.glob(os.path.join(a.root, "*", "analyze", "rep_*.json"))):
        arm_dir = os.path.dirname(os.path.dirname(ap_))
        rep = int(os.path.basename(ap_)[4:-5])
        if a.reps is not None and rep >= a.reps:
            continue
        ot = os.path.join(arm_dir, "coverage", f"rep_{rep:02d}_over_time.json")
        if not os.path.isfile(ot):
            skipped += 1
            continue
        fp = final_point(json.load(open(ot)))
        if fp is None:
            skipped += 1
            continue
        rec = json.load(open(ap_))
        new = dict(rec)
        new["source_lines_covered"] = fp["covered_lines"]
        if "covered_lines_all" in fp:
            new["source_lines_covered_all"] = fp["covered_lines_all"]
        for k, v in fp.items():
            if k.startswith("covered_lines_L"):
                new["source_lines_" + k[len("covered_lines_"):]] = v
            elif k.startswith("removed_"):
                new["source_" + k] = v
        if new != rec:
            changed += 1
            if not a.dry_run:
                with open(ap_ + ".tmp", "w") as f:
                    json.dump(new, f, indent=2)
                os.replace(ap_ + ".tmp", ap_)
    print(f"{'would update' if a.dry_run else 'updated'} {changed} analyze/rep_NN.json files; {skipped} reps without a coverage series left alone")


if __name__ == "__main__":
    main()
