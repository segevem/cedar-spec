#!/usr/bin/env python3
"""Build SUMMARY.md: one per-arm table per results root, from a finished run's result files.

Usage:
  summarize.py --root val=PATH/val:"validation DRT" --root symcc=PATH/symcc:"SymCC never-errors" \
               [--out SUMMARY.md] [--title TEXT] [--caveat TEXT ...] [--exclude-invalid] [--no-gettag]

Each --root is NAME=DIR[:Title]; DIR is a downloaded results tree (fetch_results.sh ... summary),
laid out as <DIR>/<arm>/{throughput,coverage,analyze}/... plus <DIR>/manifest.json.

Columns (per arm), and where each comes from:
  reps                      number of reps with a coverage/rep_NN_over_time.json (reps that failed the
                            integrity gate have none; they are listed in invalid_reps.json)
  attempts, valid (median)  throughput/probe_final_rep_NN.json of every rep that has one
  valid per s               median valid / run_secs of manifest.json
  DRT violations            sum over reps of probe_final "violations" (disagreements the PROBE saw; the
                            known action-spelling divergence is NOT counted as a violation, see README)
  scoped lines L3 / L0 / all  final point of coverage/rep_NN_over_time.json, median over reps:
                            covered_lines_L3 (in scope, minus annotation/template/error lines), covered_lines_L0
                            (in scope plus the candidate lines), covered_lines_all (unscoped)
  3-paths, unique inputs, nodes  mean_3paths, mean_unique_inputs, mean_node_count of analyze/summary.json
                            ("-" while the k-path analysis has not finished)
The getTag table comes from <DIR>/features_summary.json (written by plot_features.py): the share of policies
with a getTag anywhere (node:getTag), guarded by a hasTag on the same receiver and key, and unguarded.
With the per-rep feature windows (<arm>/features/rep_NN.json or <arm>/features_rep_NN.json) it also states
how the share of the first arm named by --trend-arm (default hw-guided) moves over the run.
Standard library only (numpy is used for the trend if present).
"""
import argparse
import collections
import glob
import json
import os
import statistics as st
import sys


def load(path, default=None):
    try:
        with open(path) as f:
            return json.load(f)
    except (OSError, ValueError):
        return default


def final_point(over_time):
    pts = over_time if isinstance(over_time, list) else (over_time.get("points") or over_time.get("data") or [])
    return pts[-1] if pts else {}


def median_int(xs):
    return int(st.median(xs)) if xs else None


def fmt(x, comma=False):
    if x is None:
        return "-"
    return f"{x:,}" if comma else f"{x}"


def arm_names(root):
    m = load(os.path.join(root, "manifest.json"), {})
    names = [a["name"] if isinstance(a, dict) else a for a in m.get("approaches", [])]
    if not names:
        names = sorted(d for d in os.listdir(root) if os.path.isdir(os.path.join(root, d, "throughput")))
    return names, m


def invalid_set(root):
    inv = load(os.path.join(root, "invalid_reps.json"), {}) or {}
    out = collections.defaultdict(set)
    for arm, reps in inv.items():
        if isinstance(reps, dict):
            out[arm] = {int(r) for r in reps}
        elif isinstance(reps, list):
            out[arm] = {int(r) for r in reps}
    return out


def table_for_root(name, root, title, exclude_invalid):
    arms, manifest = arm_names(root)
    run_secs = manifest.get("run_secs")
    invalid = invalid_set(root) if exclude_invalid else {}
    out = [f"\n## {title}\n",
           "| arm | reps | attempts (median) | valid (median) | valid per s | DRT violations (probe, sum over reps) | "
           "scoped lines (L3, median) | L0 (with error lines) | all lines | 3-paths (mean) | unique inputs (mean) | mean nodes |",
           "|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for a in arms:
        P = []
        for f in sorted(glob.glob(os.path.join(root, a, "throughput", "probe_final_rep_*.json"))):
            rep = int(os.path.basename(f)[len("probe_final_rep_"):-5])
            if rep in invalid.get(a, ()):
                continue
            d = load(f)
            if d:
                P.append(d)
        att = median_int([p["attempts"] for p in P])
        val = median_int([p["valid"] for p in P])
        vio = sum((p.get("violations") or 0) for p in P) if P else None
        secs = run_secs or (median_int([p.get("elapsed_secs", 0) for p in P]) if P else None)
        vps = f"{val / secs:.0f}" if (val is not None and secs) else "-"
        fin = collections.defaultdict(list)
        for f in sorted(glob.glob(os.path.join(root, a, "coverage", "rep_*_over_time.json"))):
            for k, v in final_point(load(f, [])).items():
                if isinstance(v, (int, float)) and not isinstance(v, bool):
                    fin[k].append(v)
        S = load(os.path.join(root, a, "analyze", "summary.json"), {}) or {}
        m = lambda k: median_int(fin[k]) if fin.get(k) else None
        mean = lambda k, nd=0, comma=True: ((f"{S[k]:,.{nd}f}" if comma else f"{S[k]:.{nd}f}") if k in S else "-")
        out.append(f"| {a} | {len(fin.get('covered_lines', []))} | {fmt(att, True)} | {fmt(val, True)} | {vps} | "
                   f"{fmt(vio, True)} | {fmt(m('covered_lines_L3'))} | {fmt(m('covered_lines_L0'))} | {fmt(m('covered_lines_all'))} | "
                   f"{mean('mean_3paths', comma=False)} | {mean('mean_unique_inputs')} | {mean('mean_node_count', 1)} |")
    return out, arms


def gettag_table(root, arms):
    s = load(os.path.join(root, "features_summary.json"))
    if not s:
        return []
    F = s.get("features", {})
    need = ("node:getTag", "getTag:guarded", "getTag:unguarded")
    if not all(k in F for k in need):
        return []
    out = ["| arm | any getTag | guarded by hasTag | unguarded |", "|---|---|---|---|"]
    for a in arms:
        try:
            g = lambda k: 100 * F[k]["by_arm"][a]["mean"]
            out.append(f"| {a} | {g(need[0]):.3f}% | {g(need[1]):.3f}% | {g(need[2]):.3f}% |")
        except KeyError:
            out.append(f"| {a} | - | - | - |")
    return out


def feature_windows(root, arm, rep):
    for p in (os.path.join(root, arm, "features", f"rep_{rep:02d}.json"), os.path.join(root, arm, f"features_rep_{rep:02d}.json")):
        d = load(p)
        if d:
            return d
    return None


def gettag_trend(root, arm):
    """Median over reps of the share of policies with a getTag, by quarter of the run."""
    try:
        import numpy as np
    except ImportError:
        return None
    Q = []
    for rep in range(100):
        d = feature_windows(root, arm, rep)
        if d is None:
            if rep == 0:
                return None
            break
        n = d["feature_names"]
        if "node:getTag" not in n:
            return None
        W = d["windows"]
        ig = n.index("node:getTag")
        pol = np.array([max(w["policies"], 1) for w in W])
        g = np.array([w["pres"][ig] for w in W]) / pol * 100
        q = len(W) // 4
        if q == 0:
            return None
        Q.append([g[i * q:(i + 1) * q].mean() for i in range(4)])
    if not Q:
        return None
    Q = np.array(Q)
    return np.median(Q, 0), len(Q)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", action="append", required=True, help="NAME=DIR[:Title]")
    ap.add_argument("--out", default="SUMMARY.md")
    ap.add_argument("--title", default="EC2 run summary")
    ap.add_argument("--caveat", action="append", default=[], help="a line for the caveats paragraph (repeatable)")
    ap.add_argument("--exclude-invalid", action="store_true", help="leave reps listed in invalid_reps.json out of the probe columns too")
    ap.add_argument("--no-gettag", action="store_true")
    ap.add_argument("--gettag-root", default=None, help="name of the root whose features_summary.json gives the getTag table (default: the first root that has one)")
    ap.add_argument("--trend-arm", default="hw-guided")
    a = ap.parse_args()

    out = [f"# {a.title}\n"]
    if a.caveat:
        out.append("Caveats: " + "; ".join(a.caveat) + "\n")
    roots = []
    for spec in a.root:
        name, _, rest = spec.partition("=")
        path, _, title = rest.partition(":")
        if not os.path.isdir(path):
            sys.exit(f"--root {spec}: {path} is not a directory")
        roots.append((name, path, title or name))
    gt_done = False
    for name, path, title in roots:
        lines, arms = table_for_root(name, path, title, a.exclude_invalid)
        out += lines
    for name, path, title in roots:
        if a.no_gettag or gt_done or (a.gettag_root and a.gettag_root != name):
            continue
        arms, _ = arm_names(path)
        gt = gettag_table(path, arms)
        if gt:
            out += [f"\n## getTag ({title}, share of policies, all reps; syntactic)\n"] + gt
            tr = gettag_trend(path, a.trend_arm)
            if tr:
                med, n = tr
                out.append(f"\n{a.trend_arm}: share of policies with a getTag by quarter of the run (median over {n} reps): "
                           + " -> ".join(f"{x:.3f}%" for x in med) + ".")
            gt_done = True
    out.append("\nFiles: per-arm plots and JSON next to the tables in each root (over_time_*.png, levels_*.png, coverage_*.png, features_*.png).")
    with open(a.out, "w") as f:
        f.write("\n".join(out) + "\n")
    print(f"wrote {a.out}")


if __name__ == "__main__":
    main()
