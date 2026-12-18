#!/usr/bin/env python3
"""A metric over time, with the per-run median and a bootstrap 95% CI of that median.

Usage: plot_over_time.py --root <dir> [--metric source_lines_covered] [--reps N]

Metrics:
  throughput            valid inputs so far, from the PROBE's timeline (no logging, full speed)
  throughput_rate       valid inputs per second, from the probe's timeline
  source_lines_covered  source lines covered, from the replay of the COLLECT's corpus. Only the real
                        samples (one per replay range) are drawn, as markers joined by lines; each
                        rep's last point (its final coverage) is kept.
  cumulative_3paths, cumulative_2paths, unique_inputs, unique_skeletons
                        k-path and diversity counts of the corpus, placed in time by the PROBE's clock (attempt index -> probe seconds), not the collect's
                        timeline

Every series is read through `rundata`: a missing file is an error, not a zero and not another
rep's data. A rep that stopped before the run length keeps its final value for the rest of the
time axis, and the legend says how many reps did. A rep that failed the replay's integrity gate is
left out, and the legend says that too.
"""
import argparse
import os
import sys
import warnings

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import rundata as D

warnings.filterwarnings("ignore", message="All-NaN slice encountered")

CUMULATIVE = ("throughput", "cumulative_3paths", "cumulative_2paths", "unique_inputs",
              "unique_skeletons")


def rep_series(root, name, rep, metric):
    """(x seconds, y) of one rep, starting at the origin (0, 0) for cumulative metrics."""
    if metric == "throughput":
        t, v, _ = D.probe_timeline(root, name, rep)
        return t, v
    if metric == "throughput_rate":
        t, v, _ = D.probe_timeline(root, name, rep)
        dt = np.diff(t)
        return t[1:], np.diff(v) / np.where(dt > 0, dt, 1.0)  # each interval's rate, at its end
    doc = D.load_json(os.path.join(root, name, "analyze", f"rep_{rep:02d}.json"))
    ds = doc.get("diversity_over_time")
    if not ds:
        raise D.DataError(f"{name} rep {rep}: analyze/rep_{rep:02d}.json has no diversity_over_time")
    idx = np.array([0] + [d["input_idx"] for d in ds], dtype=float)
    y = np.array([0] + [d[metric] for d in ds], dtype=float)
    vc, ts = D.time_map(root, name, rep)
    return np.interp(idx, vc, ts), y


def nan_ci(M, rng, resamples):
    n = M.shape[0]
    med = np.nanmedian(M, axis=0)
    if n <= 1:
        return med, med.copy(), med.copy()
    boot = np.nanmedian(M[rng.integers(0, n, size=(resamples, n))], axis=1)
    return med, np.nanpercentile(boot, 2.5, axis=0), np.nanpercentile(boot, 97.5, axis=0)


def grid_curve(root, name, reps, metric, grid, rng, resamples):
    """Median and CI of the metric over reps, on a common time grid. Cumulative metrics keep each
    rep's last value after its last sample; the rate is left empty there."""
    secs = D.run_secs(root)
    bad = D.invalid_reps(root, name)
    probe_only = metric in ("throughput", "throughput_rate")
    rows, used, early = [], [], []
    for rep in range(reps):
        if rep in bad and not probe_only:
            continue
        x, y = rep_series(root, name, rep, metric)
        yi = np.interp(grid, x, y)
        yi[grid > x[-1]] = y[-1] if metric in CUMULATIVE else np.nan
        rows.append(yi)
        used.append(rep)
        if D.stopped_early(root, name, rep, secs, "probe" if probe_only else "collect"):
            early.append(rep)
    if not rows:
        return None
    M = np.vstack(rows)
    med, lo, hi = D.boot_median_ci(M, rng, resamples) if metric in CUMULATIVE else nan_ci(M, rng, resamples)
    return {"x": grid, "y": med, "lo": lo, "hi": hi, "n": len(used), "early": early,
            "invalid": {} if probe_only else bad, "reps": used}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True)
    ap.add_argument("--metric", default="cumulative_3paths")
    ap.add_argument("--reps", type=int, default=20)
    ap.add_argument("--resamples", type=int, default=5000)
    ap.add_argument("--grid", type=int, default=400, help="time-grid points (not for source_lines_covered)")
    ap.add_argument("--zoom", action="store_true", help="zoom y to the second half of the time axis")
    ap.add_argument("--xscale", default="linear", choices=["linear", "symlog"])
    args = ap.parse_args()

    rng = np.random.default_rng(2024)
    names = D.arm_names(args.root)
    colors = plt.cm.tab10(np.linspace(0, 1, max(len(names), 1)))
    fig, ax = plt.subplots(figsize=(11, 6.5))
    secs = D.run_secs(args.root)
    probe_only = args.metric in ("throughput", "throughput_rate")
    curves = []
    try:
        for ci, name in enumerate(names):
            if args.metric == "source_lines_covered":
                c = D.coverage_curve(args.root, name, args.reps, "covered_lines", rng, args.resamples)
            else:
                # every time axis is the probe's clock
                xmax = secs or max(D.probe_timeline(args.root, name, r)[0][-1] for r in range(args.reps))
                grid = np.linspace(0.0, xmax, 3 * args.grid if args.metric == "throughput_rate" else args.grid)
                c = grid_curve(args.root, name, args.reps, args.metric, grid, rng, args.resamples)
            if c:
                curves.append((name, colors[ci], c))
    except D.DataError as e:
        sys.exit(f"ERROR: {e}")

    for name, color, c in curves:
        label = D.label_for(name, c)
        if args.metric == "source_lines_covered":
            # real samples as markers, joined by straight lines; the origin has no marker
            ax.plot(c["x"], c["y"], "-", color=color, lw=1.4, label=label)
            ax.plot(c["x"][c["real"]], c["y"][c["real"]], "o", color=color, ms=4)
        else:
            ax.plot(c["x"], c["y"], "-", color=color, lw=1.8, label=label)
        ax.fill_between(c["x"], c["lo"], c["hi"], color=color, alpha=0.18)
        if c["early"]:
            print(f"{name}: reps stopped early (values carried forward): {c['early']}")
        if c["invalid"]:
            print(f"{name}: reps excluded as INVALID: {c['invalid']}")

    if args.zoom and curves:
        los = np.concatenate([c["lo"][c["x"] >= c["x"][-1] * 0.5] for _, _, c in curves])
        his = np.concatenate([c["hi"][c["x"] >= c["x"][-1] * 0.5] for _, _, c in curves])
        pad = max((np.nanmax(his) - np.nanmin(los)) * 0.12, 1.0)
        ax.set_ylim(np.nanmin(los) - pad, np.nanmax(his) + pad)
    if args.xscale == "symlog":
        ax.set_xscale("symlog", linthresh=30.0)
    ax.set_xlabel("time (s) on the probe's clock" + ("" if probe_only else
                  " (each input placed at the probe's time for its attempt index)"))
    ylab = {"throughput": "valid inputs (cumulative)", "throughput_rate": "valid inputs per second"}.get(args.metric, args.metric.replace("_", " "))
    ax.set_ylabel(ylab)
    ax.set_title(f"{ylab} over time: per-run median and 95% bootstrap CI of the median")
    ax.grid(alpha=0.3)
    ax.legend(fontsize=8, ncol=2)
    ax.set_xlim(left=0)
    fig.tight_layout()
    suffix = "_symlog" if args.xscale == "symlog" else ""
    out = os.path.join(args.root, f"over_time_{args.metric}{suffix}.png")
    fig.savefig(out, dpi=130)
    print("wrote", os.path.abspath(out))


if __name__ == "__main__":
    main()
