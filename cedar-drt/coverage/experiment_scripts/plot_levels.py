#!/usr/bin/env python3
"""The stacked coverage levels L0..L3 per arm, over time and at the end of the run.

  L0  covered lines of the scope plus the candidate lines of its files
  L1  L0 minus the annotation mask
  L2  L1 minus the template mask
  L3  L2 minus the error mask (what is left is error-free, annotation-free, static code)

Written to <root>/:
  levels_over_time.png   one panel per arm, four curves (per-run median, 95% bootstrap CI of the median;
                         real replay samples as markers, the time axis is the probe's clock as everywhere:
                         `rundata.coverage_curve`), the headline (in scope, no candidates) dashed
  levels_final.png       the final median per arm and level, with the CI, and the lines each mask removed
  levels_table.txt       the same numbers as text (final median [CI]; lines removed; mask sizes)

The levels need a replay with COVERAGE_SCOPE_FILE (and `apply_levels.py` after `falsify_masks.py`). A
rep without them is an error, not a zero. A rep that failed the integrity gate is left out and counted
in the legend, as in the other plots.
"""
import argparse
import os
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import rundata as D

LEVELS = [("covered_lines_L0", "L0 scoped + candidates", "#4c78a8"),
          ("covered_lines_L1", "L1 - annotation mask", "#f58518"),
          ("covered_lines_L2", "L2 - template mask", "#54a24b"),
          ("covered_lines_L3", "L3 - error mask", "#b279a2")]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True)
    ap.add_argument("--reps", type=int, default=20)
    ap.add_argument("--resamples", type=int, default=5000)
    ap.add_argument("--xscale", default="linear", choices=["linear", "symlog"])
    a = ap.parse_args()

    rng = np.random.default_rng(2024)
    names = D.arm_names(a.root)
    curves = {}
    try:
        for name in names:
            head = D.coverage_curve(a.root, name, a.reps, "covered_lines", rng, a.resamples)
            if head is None:
                continue
            curves[name] = {"head": head}
            for key, _, _ in LEVELS:
                curves[name][key] = D.coverage_curve(a.root, name, a.reps, key, rng, a.resamples, strict=True)
    except D.DataError as e:
        sys.exit(f"ERROR: {e}")
    if not curves:
        sys.exit("ERROR: no arm has coverage")

    arms = list(curves)
    n = len(arms)
    ncol = min(3, n)
    nrow = -(-n // ncol)
    fig, axes = plt.subplots(nrow, ncol, figsize=(5.2 * ncol, 3.8 * nrow), squeeze=False, sharey=True)
    for ax in axes.flat[n:]:
        ax.axis("off")
    for ax, name in zip(axes.flat, arms):
        c = curves[name]
        h = c["head"]
        ax.plot(h["x"], h["y"], "--", color="#555555", lw=1.2, label="headline (in scope)")
        for key, label, color in LEVELS:
            cv = c[key]
            ax.plot(cv["x"], cv["y"], "-", color=color, lw=1.6, label=label)
            ax.plot(cv["x"][cv["real"]], cv["y"][cv["real"]], "o", color=color, ms=3)
            ax.fill_between(cv["x"], cv["lo"], cv["hi"], color=color, alpha=0.15)
        ax.set_title(D.label_for(name, h), fontsize=8)
        ax.grid(alpha=0.3)
        ax.set_xlim(left=0)
        if a.xscale == "symlog":
            ax.set_xscale("symlog", linthresh=30.0)
        if h["early"]:
            print(f"{name}: reps stopped early (final coverage carried forward): {h['early']}")
        if h["invalid"]:
            print(f"{name}: reps excluded as INVALID: {h['invalid']}")
    ymax = max(float(np.nanmax(c[k]["hi"])) for c in curves.values() for k, _, _ in LEVELS) * 1.05
    for ax in axes.flat[:n]:
        ax.set_ylim(0, ymax)
    for ax in axes[-1]:
        ax.set_xlabel("time (s), probe's clock")
    for ax in axes[:, 0]:
        ax.set_ylabel("covered lines in scope")
    axes.flat[0].legend(fontsize=7, loc="lower right")
    fig.suptitle("Coverage levels: scope + candidates (L0), minus annotation, template, error masks (L1-L3); "
                 "median and 95% CI of the median", fontsize=10)
    fig.tight_layout(rect=(0, 0, 1, 0.96))
    out = os.path.join(a.root, "levels_over_time.png")
    fig.savefig(out, dpi=130)
    print("wrote", os.path.abspath(out))

    # final levels per arm
    fig, ax = plt.subplots(figsize=(max(7.0, 1.6 * n + 2), 4.8))
    w = 0.2
    lines = []
    for j, (key, label, color) in enumerate(LEVELS):
        med = np.array([curves[x][key]["y"][-1] for x in arms])
        lo = np.array([curves[x][key]["lo"][-1] for x in arms])
        hi = np.array([curves[x][key]["hi"][-1] for x in arms])
        ax.bar(np.arange(n) + (j - 1.5) * w, med, w, color=color, label=label,
               yerr=[med - lo, hi - med], capsize=2, error_kw={"lw": 0.8})
    ax.set_xticks(range(n))
    ax.set_xticklabels(arms, rotation=25, ha="right", fontsize=8)
    ax.set_ylabel("covered lines in scope at the end of the run")
    ax.set_title("Final coverage by level (median, 95% CI of the median)", fontsize=10)
    ax.legend(fontsize=8)
    ax.grid(axis="y", alpha=0.3)
    fig.tight_layout()
    out2 = os.path.join(a.root, "levels_final.png")
    fig.savefig(out2, dpi=130)
    print("wrote", os.path.abspath(out2))

    # text table
    rows = [f"{'arm':30s} {'headline':>9s} {'L0':>16s} {'L1':>16s} {'L2':>16s} {'L3':>16s}  removed(ann/tmpl/err)  L3/L0"]
    for x in arms:
        f = lambda k: (curves[x][k]["y"][-1], curves[x][k]["lo"][-1], curves[x][k]["hi"][-1])
        L = [f(k) for k, _, _ in LEVELS]
        rm = [L[i][0] - L[i + 1][0] for i in range(3)]
        rows.append(f"{x:30s} {curves[x]['head']['y'][-1]:9.0f} " +
                    " ".join(f"{m:7.0f}[{lo:.0f},{hi:.0f}]".rjust(16) for m, lo, hi in L) +
                    f"  {rm[0]:.0f}/{rm[1]:.0f}/{rm[2]:.0f}".ljust(24) + f"  {L[3][0] / max(L[0][0], 1):.3f}")
    mp = os.path.join(a.root, "masks_applied.json")
    if os.path.isfile(mp):
        sz = D.load_json(mp)["sizes"]
        rows.append("")
        rows.append(f"scope {sz['scope_lines']} lines in {sz['scope_files']} files; universe {sz['universe_lines']}")
        for ft, d in sz["masks"].items():
            rows.append(f"mask {ft}: {d['candidates']} candidates, {d['candidates_in_scope_files']} in scope files, "
                        f"applied {d['mask_in_scope_files']}")
    open(os.path.join(a.root, "levels_table.txt"), "w").write("\n".join(rows) + "\n")
    print("\n".join(rows))


if __name__ == "__main__":
    main()
