#!/usr/bin/env python3
"""Coverage over time, all lines (dashed) and with the error and annotation lines left out (solid).

x is the wall-clock time of each rep's COLLECT run: the corpus index of a replay sample is mapped
to a time on the PROBE's clock through the input's attempt index (`rundata.time_map`). Only the replay's real samples
are drawn (markers, joined by straight lines; the line between two samples is not measured). The
curve starts at (0, 0), and each rep's final point is kept. A rep that has fewer samples than the
others (it stopped early, or made fewer inputs) is not cut off at the shortest: its final value is
carried forward and the legend counts such reps. A rep that failed the integrity gate is left out
and counted in the legend. A missing file is an error.
"""
import argparse
import os
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import rundata as D

COLORS = ["#1f77b4", "#d62728", "#2ca02c", "#9467bd", "#ff7f0e", "#8c564b", "#e377c2", "#17becf"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True)
    ap.add_argument("--reps", type=int, default=20)
    ap.add_argument("--out", default=None)
    ap.add_argument("--ymin", type=float, default=0.0)
    ap.add_argument("--ymax", type=float, default=None, help="set with --ymin for a zoomed view")
    ap.add_argument("--zoom", action="store_true", help="zoom y to the second half of the time axis")
    ap.add_argument("--xscale", default="linear", choices=["linear", "symlog"])
    ap.add_argument("--resamples", type=int, default=5000)
    a = ap.parse_args()

    rng = np.random.default_rng(2024)
    names = D.arm_names(a.root)
    fig, ax = plt.subplots(figsize=(10, 6.2))
    rows = []
    try:
        for i, name in enumerate(names):
            raw = D.coverage_curve(a.root, name, a.reps, "covered_lines", rng, a.resamples)
            exc = D.coverage_curve(a.root, name, a.reps, "covered_lines_excl", rng, a.resamples)
            if raw is not None:
                rows.append((name, COLORS[i % len(COLORS)], raw, exc))
    except D.DataError as e:
        sys.exit(f"ERROR: {e}")

    for name, c, raw, exc in rows:
        ax.plot(raw["x"], raw["y"], "--", color=c, alpha=0.45, lw=1.3, label=f"{D.label_for(name, raw)}, all lines")
        ax.plot(raw["x"][raw["real"]], raw["y"][raw["real"]], "o", color=c, alpha=0.45, ms=3.5)
        ax.fill_between(raw["x"], raw["lo"], raw["hi"], color=c, alpha=0.08)
        ax.plot(exc["x"], exc["y"], "-", color=c, lw=2.0, label=f"{name}, error+annotation excluded")
        ax.plot(exc["x"][exc["real"]], exc["y"][exc["real"]], "o", color=c, ms=4.5)
        ax.fill_between(exc["x"], exc["lo"], exc["hi"], color=c, alpha=0.12)
        if raw["early"]:
            print(f"{name}: reps stopped early (final coverage carried forward): {raw['early']}")
        if raw["invalid"]:
            print(f"{name}: reps excluded as INVALID: {raw['invalid']}")

    if a.zoom and rows:
        los, his = [], []
        for _, _, raw, exc in rows:
            keep = exc["x"] >= exc["x"][-1] * 0.5
            los += [raw["lo"][keep], exc["lo"][keep]]
            his += [raw["hi"][keep], exc["hi"][keep]]
        lo_, hi_ = float(np.nanmin(np.concatenate(los))), float(np.nanmax(np.concatenate(his)))
        pad = max((hi_ - lo_) * 0.12, 1.0)
        a.ymin, a.ymax = lo_ - pad, hi_ + pad
    if a.xscale == "symlog":
        ax.set_xscale("symlog", linthresh=30.0)
    ax.set_xlabel("time (s) on the probe's clock (attempt index -> probe seconds)")
    ax.set_ylabel("covered region-lines")
    ax.set_title("Line coverage over time: per-run median and 95% bootstrap CI of the median\n"
                 "solid = error+annotation lines excluded, dashed = all lines; markers are real samples",
                 fontsize=10)
    ax.set_ylim(bottom=a.ymin, top=a.ymax)
    ax.set_xlim(left=0)
    ax.grid(alpha=0.3)
    handles, labels = ax.get_legend_handles_labels()
    out = a.out or os.path.join(a.root, "over_time_source_lines_excluded.png")
    ax.legend(handles=handles, fontsize=8, ncol=2, framealpha=0.95)
    fig.tight_layout()
    fig.savefig(out, dpi=130)
    print("saved", out)


if __name__ == "__main__":
    main()
