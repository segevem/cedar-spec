#!/usr/bin/env python3
"""Coverage over the first seconds of each run (median and 95% bootstrap CI over reps), one panel per window.

Usage: early_zoom.py --root RESULTS_DIR [--out PNG] [--reps 15] [--xmax 30 300] [--key covered_lines]
                     [--arms a,b,c] [--title TEXT]

Reads what fetch_results.sh `summary timelines` downloads: <root>/manifest.json, <arm>/coverage/rep_NN_over_time.json,
<arm>/throughput/*, <arm>/cut/rep_NN.json, <arm>/collect/_fuzz_stats_rep_NN.json. It uses the SAME curve as the
over-time plots (experiment_scripts/rundata.coverage_curve): each point is a REAL replay sample (coverage after
1k, 2k, 4k, ... inputs, then every 64k) placed on the probe's clock through the input's attempt index, and the
curve starts at (0, 0).
CAVEAT (the reason this plot exists): the replay ranges are geometric, so the first real sample of a fast
generator is already at several seconds, and the segment between (0,0) and it is INTERPOLATED, not measured.
Markers show the real samples; read the early rise from them. cov_early.py (experiment_scripts) measures
the first seconds densely by replaying small chunks, if that resolution is needed.
--key: covered_lines (headline: in scope), covered_lines_L3 (the same, after removing the candidate
feature lines), covered_lines_all (unscoped).
"""
import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
EXP = os.environ.get("EXP_SCRIPTS") or os.path.normpath(os.path.join(HERE, "..", "..", "..", "experiment_scripts"))
sys.path.insert(0, EXP)

import matplotlib  # noqa: E402
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
import rundata as D  # noqa: E402


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", required=True)
    ap.add_argument("--out", default=None)
    ap.add_argument("--reps", type=int, default=15)
    ap.add_argument("--xmax", type=float, nargs="+", default=[30, 300])
    ap.add_argument("--key", default="covered_lines")
    ap.add_argument("--arms", default=None)
    ap.add_argument("--title", default=None)
    ap.add_argument("--resamples", type=int, default=500)
    a = ap.parse_args()

    m = json.load(open(os.path.join(a.root, "manifest.json")))
    arms = a.arms.split(",") if a.arms else [x["name"] for x in m["approaches"]]
    out = a.out or os.path.join(a.root, "coverage_early_zoom.png")
    rng = np.random.default_rng(1)
    fig, axs = plt.subplots(1, len(a.xmax), figsize=(6.5 * len(a.xmax), 4.6), squeeze=False)
    plotted = 0
    for ax, xmax in zip(axs[0], a.xmax):
        for arm in arms:
            c = D.coverage_curve(a.root, arm, a.reps, a.key, rng, a.resamples)
            if c is None:
                print(f"  {arm}: no coverage data, skipped", file=sys.stderr)
                continue
            x, y, lo, hi, real = (np.array(c[k]) for k in ("x", "y", "lo", "hi", "real"))
            sel = x <= xmax
            ax.plot(x[sel], y[sel], label=f"{arm} (n={c['n']})", lw=1.3)
            ax.fill_between(x[sel], lo[sel], hi[sel], alpha=0.15)
            r = sel & real
            ax.plot(x[r], y[r], ".", color=ax.lines[-1].get_color(), ms=6)   # the real samples
            plotted += 1
        ax.set_xlim(0, xmax)
        ax.set_xlabel("time (s) on the probe's clock")
        ax.set_ylabel(f"covered lines ({a.key.replace('covered_lines', 'in scope').replace('in scope_', '')})")
        ax.set_title(f"first {xmax:g} s")
        ax.grid(alpha=0.3)
    if not plotted:
        sys.exit("no arm had coverage data: did you fetch `summary timelines`?")
    axs[0][0].legend(fontsize=7)
    fig.suptitle(a.title or "coverage early in the run (median, 95% CI; dots = real replay samples, lines between them interpolated)", fontsize=10)
    fig.tight_layout()
    fig.savefig(out, dpi=130)
    print("wrote", out)


if __name__ == "__main__":
    main()
