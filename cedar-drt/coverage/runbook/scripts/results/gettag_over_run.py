#!/usr/bin/env python3
"""A feature's incidence over the run, from the per-rep feature windows (windows of 1000 inputs, corpus order).

Usage: gettag_over_run.py --root RESULTS_DIR [--out PNG] [--rep 0] [--arms a,b,c] [--feature node:getTag]
                          [--guarded getTag:guarded --unguarded getTag:unguarded] [--error i:val_err:UnsafeTagAccess]

Default feature: getTag. Left panel: % of policies in each window that contain the feature (any / guarded by
a hasTag on the same receiver and key / unguarded; the split only for the first arm, as in the original
analysis). Right panel: % of inputs whose strict validation reports --error (UnsafeTagAccess = an unguarded
getTag the validator rejects; 0 for an arm that has none). Also prints the mean by quarter of the run.
Reads <arm>/features/rep_NN.json (fetch_results.sh features0 / features) or <arm>/features_rep_NN.json.
Feature names are those of the file's `feature_names` (`python3 -c "import json;print(json.load(open(F))['feature_names'])"`).
"""
import argparse
import json
import os
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def find(root, arm, rep):
    for p in (os.path.join(root, arm, "features", f"rep_{rep:02d}.json"), os.path.join(root, arm, f"features_rep_{rep:02d}.json")):
        if os.path.isfile(p):
            return p
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", required=True)
    ap.add_argument("--out", default=None)
    ap.add_argument("--rep", type=int, default=0)
    ap.add_argument("--arms", default=None, help="comma list; default: the arms of manifest.json that have the file")
    ap.add_argument("--feature", default="node:getTag")
    ap.add_argument("--guarded", default="getTag:guarded")
    ap.add_argument("--unguarded", default="getTag:unguarded")
    ap.add_argument("--error", default="i:val_err:UnsafeTagAccess")
    ap.add_argument("--label", default="getTag")
    ap.add_argument("--smooth", type=int, default=10, help="moving average over this many windows for DRAWING (the printed quarter means are unsmoothed); 1 = raw")
    a = ap.parse_args()

    arms = a.arms.split(",") if a.arms else [x["name"] for x in json.load(open(os.path.join(a.root, "manifest.json")))["approaches"]]
    res, first = {}, None
    for arm in arms:
        p = find(a.root, arm, a.rep)
        if not p:
            print(f"  {arm}: no feature file for rep {a.rep}, skipped", file=sys.stderr)
            continue
        d = json.load(open(p))
        names, W = d["feature_names"], d["windows"]
        if a.feature not in names:
            print(f"  {arm}: feature {a.feature} not in the file", file=sys.stderr)
            continue
        x = np.cumsum([w["inputs"] for w in W])
        pol = np.array([max(w["policies"], 1) for w in W])
        ins = np.array([max(w["inputs"], 1) for w in W])
        col = lambda n: (np.array([w["pres"][names.index(n)] for w in W]) / pol * 100) if n in names else None
        err = np.array([w.get("dynamic", {}).get(a.error, 0) for w in W], dtype=float) / ins * 100
        res[arm] = (x, col(a.feature), col(a.unguarded), col(a.guarded), err)
        first = first or arm
        q = max(len(x) // 4, 1)
        quarters = lambda v: [round(float(v[i * q:(i + 1) * q].mean()), 3) for i in range(4)]
        print(f"{arm}: {len(x)} windows; {a.label} % of policies by quarter {quarters(res[arm][1])}; error % of inputs by quarter {quarters(err)}")
    if not res:
        sys.exit("nothing to plot")
    sm = lambda v: v if (v is None or a.smooth <= 1) else np.convolve(v, np.ones(a.smooth) / a.smooth, mode="same")
    fig, ax = plt.subplots(1, 2, figsize=(13, 4.5))
    for arm, (x, g, gu, gg, e) in res.items():
        ax[0].plot(x, sm(g), label=f"{arm} (any {a.label})")
        if arm == first and gu is not None and gg is not None:
            ax[0].plot(x, sm(gu), "--", label=f"{arm} unguarded")
            ax[0].plot(x, sm(gg), ":", label=f"{arm} guarded")
        ax[1].plot(x, sm(e), label=arm)
    ax[0].set_xlabel(f"inputs (corpus index, rep {a.rep:02d})"); ax[0].set_ylabel(f"% of policies in window with a {a.label}")
    ax[0].legend(fontsize=7); ax[0].set_title(f"{a.label} over the run (windows of 1000 inputs, mean of {a.smooth})")
    ax[1].set_xlabel(f"inputs (corpus index, rep {a.rep:02d})"); ax[1].set_ylabel(f"% of inputs with validation error {a.error.split(':')[-1]}")
    ax[1].legend(fontsize=7); ax[1].set_title("inputs the validator rejects for it")
    fig.tight_layout()
    out = a.out or os.path.join(a.root, "gettag_over_run.png")
    fig.savefig(out, dpi=130)
    print("wrote", out)


if __name__ == "__main__":
    main()
