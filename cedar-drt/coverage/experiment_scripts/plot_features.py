#!/usr/bin/env python3
"""Feature incidence by arm, from `feature_hist`'s output (`<arm>/features/rep_NN.json`).

Usage: plot_features.py --root <dir> [--reps N] [--over-time f1,f2,...] [--arms a,b]

Writes, under <root>:
  features_<group>_<k>.png    incidence per policy (features counted per policy) or per input (schema
                              and validity features), one bar per arm, mean over reps with a 95%
                              bootstrap CI. Log axis; an arm that NEVER produces a feature (zero in
                              every rep) gets a red x on the left edge, and the feature's label is red.
  features_metrics.png        the numeric distributions (policy size, depth, schema sizes, ...): mean per arm
  features_over_time.png      incidence over time for the selected features (median over reps, 95% CI
                              of the median), the time axis from each rep's PROBE clock (attempt index -> probe seconds)
  features_summary.json       per feature and arm: incidence mean/CI and the reps' values; the arms that
                              never produce it; the features no arm produces
  features_table.txt          the same, as text (incidence in %)

Counting (see feature_hist.rs): kind "p" features are per policy (policies containing the feature /
policies), kind "i" features per input (inputs with it / inputs that decoded). Reps are read through
`rundata`; a rep without a features file is an error that names the file.
"""
import argparse
import json
import os
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import rundata as D

GROUPS = [  # (file group, title, predicate on the feature name)
    ("ops", "expression operators, node kinds and extension functions",
     lambda n: n.startswith(("node:", "binary:")) or (n.startswith("ext:") and n.split(":")[1] in EXT_FUNCS)),
    ("policy_detail", "expression details (literals, operands, patterns, guards, extension arguments)",
     lambda n: n.split(":")[0] in ("lit", "var", "slot", "if", "not", "neg", "and", "or", "arith", "eq", "in", "contains",
                                   "containsAny", "containsAll", "tag", "getTag", "getAttr", "hasAttr", "like", "is", "set",
                                   "record", "ext")),
    ("policy_structure", "policy structure (effect, scope, conditions, annotations, templates)",
     lambda n: n.split(":")[0] in ("p", "scope", "cond")),
    ("input", "input-level validity and structure",
     lambda n: n.startswith("i:")),
    ("schema", "schema features (per input)",
     lambda n: n.startswith("s:")),
]
EXT_FUNCS = {"ip", "isIpv4", "isIpv6", "isLoopback", "isMulticast", "isInRange", "decimal", "lessThan",
             "lessThanOrEqual", "greaterThan", "greaterThanOrEqual", "datetime", "duration", "offset",
             "durationSince", "toDate", "toTime", "toDays", "toHours", "toMinutes", "toSeconds",
             "toMilliseconds"}
DEFAULT_OVER_TIME = [
    "binary:eq", "binary:in", "binary:contains", "binary:getTag", "binary:hasTag", "binary:add",
    "node:getAttr", "node:hasAttr", "node:extHasAttr", "node:like", "node:is", "node:ext", "node:if",
    "node:set", "node:record", "getAttr:chain2", "lit:long_near_bound", "p:annotated", "p:template_linked",
    "scope:action:in_multi", "i:strict_valid", "i:symcc_all_compiled", "s:multi_env", "s:enum", "s:tags",
    "s:entity_hierarchy_deep", "s:ctx_attr:ext:ipaddr", "i:has_template",
]
PER_PAGE = 36


def boot_mean_ci(vals, rng, resamples=4000):
    v = np.asarray(vals, dtype=float)
    if len(v) <= 1:
        return float(v.mean()), float(v.mean()), float(v.mean())
    b = v[rng.integers(0, len(v), size=(resamples, len(v)))].mean(axis=1)
    return float(v.mean()), float(np.percentile(b, 2.5)), float(np.percentile(b, 97.5))


def incidence(doc, block):
    """Per-feature incidence (fraction) of one block (totals or a window): kind p over the policies,
    kind i over the inputs that decoded. NaN where the denominator is 0."""
    kinds = np.frombuffer(doc["feature_kinds"].encode(), dtype=np.uint8)
    pres = np.asarray(block["pres"], dtype=float)
    npol = float(block["policies"])
    nin = float(block["inputs"] - block["decode_failed"] - block.get("panicked", 0))
    den = np.where(kinds == ord("p"), npol, nin)
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.where(den > 0, pres / den, np.nan)


def load_arms(root, reps, arms_filter):
    man = D.manifest(root)
    if not man:
        sys.exit(f"no manifest.json under {root}")
    arms = [a["name"] for a in man["approaches"]]
    side = {a["name"]: ("derived" if str(a.get("generator", "")).startswith("lean") else "handwritten")
            for a in man["approaches"]}
    if arms_filter:
        arms = [a for a in arms if a in arms_filter]
    # INVALID reps (no valid cut: their corpus is not analyzed) are left out, and listed.
    docs = {}
    for a in arms:
        bad = D.invalid_reps(root, a)
        if bad:
            print(f"features: {a}: INVALID reps left out: {sorted(bad)}")
        docs[a] = {r: D.feature_doc(root, a, r) for r in range(reps) if r not in bad}
    first = next(iter(docs[arms[0]].values()))
    names = first["feature_names"]
    for a in arms:
        for r, d in docs[a].items():
            if d["feature_names"] != names:
                sys.exit(f"{a} rep {r}: a different feature list (feature_hist versions differ)")
    kinds = first["feature_kinds"]
    return arms, side, docs, names, kinds


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True)
    ap.add_argument("--reps", type=int, default=None)
    ap.add_argument("--over-time", default=",".join(DEFAULT_OVER_TIME))
    ap.add_argument("--arms", default="")
    args = ap.parse_args()
    root = args.root
    man = D.manifest(root)
    reps = args.reps if args.reps is not None else (man or {}).get("reps", 1)
    arms_filter = [a for a in args.arms.split(",") if a]
    arms, side, docs, names, kinds = load_arms(root, reps, arms_filter)
    rng = np.random.default_rng(1)
    colors = {a: plt.cm.tab10(i % 10) for i, a in enumerate(arms)}
    nf = len(names)

    # ---- incidence per arm: reps x features
    inc = {a: np.array([incidence(docs[a][r], docs[a][r]["totals"]) for r in docs[a]]) for a in arms}
    # occurrence totals per rep (to tell "never produced" from "zero denominator")
    pres_tot = {a: np.array([docs[a][r]["totals"]["pres"] for r in docs[a]], dtype=float) for a in arms}
    summary = {"arms": arms, "reps": reps, "side": side, "features": {}}
    never = {a: [] for a in arms}
    for f, n in enumerate(names):
        row = {}
        for a in arms:
            m, lo, hi = boot_mean_ci(np.nan_to_num(inc[a][:, f]), rng)
            row[a] = {"mean": m, "lo": lo, "hi": hi, "reps": [None if np.isnan(x) else float(x) for x in inc[a][:, f]],
                      "present_total": int(pres_tot[a][:, f].sum())}
            if pres_tot[a][:, f].sum() == 0:
                never[a].append(n)
        summary["features"][n] = {"kind": kinds[f], "by_arm": row}
    summary["never_by_arm"] = never
    summary["never_by_side"] = {s: sorted(set.intersection(*[set(never[a]) for a in arms if side[a] == s]))
                                for s in set(side[a] for a in arms) if any(side[a] == s for a in arms)}
    summary["no_arm_produces"] = [n for n in names if all(n in never[a] for a in arms)]
    # dynamic (validator error / warning kinds), per input
    dyn = {}
    for a in arms:
        tot_in = sum(docs[a][r]["totals"]["inputs"] - docs[a][r]["totals"]["decode_failed"] for r in docs[a])
        for r in docs[a]:
            for k, v in docs[a][r]["totals"]["dynamic"].items():
                dyn.setdefault(k, {}).setdefault(a, 0)
                dyn[k][a] += v
        for k in dyn:
            if a in dyn[k]:
                dyn[k][a] = dyn[k][a] / max(tot_in, 1)
    summary["dynamic_incidence"] = dyn

    # ---- the numeric metrics (mean per policy / per input)
    metrics = next(iter(docs[arms[0]].values()))["metrics"]
    msum = {}
    for a in arms:
        rows = []
        for r in docs[a]:
            m = docs[a][r]["totals"]["m"]
            rows.append([x[1] / x[0] if x[0] else np.nan for x in m])
        msum[a] = np.array(rows)
    summary["metrics"] = {met["name"]: {a: boot_mean_ci(np.nan_to_num(msum[a][:, i]), rng)[0] for a in arms}
                          for i, met in enumerate(metrics)}
    summary["metric_max"] = {met["name"]: {a: max(docs[a][r]["totals"]["m"][i][2] for r in docs[a]) for a in arms}
                             for i, met in enumerate(metrics)}
    with open(os.path.join(root, "features_summary.json"), "w") as f:
        json.dump(summary, f, indent=1)

    # ---- text table
    lines = []
    w = max(len(n) for n in names) + 1
    lines.append(f"{'feature':{w}}" + "".join(f"{a[:22]:>24}" for a in arms))
    for f, n in enumerate(names):
        cells = []
        for a in arms:
            e = summary["features"][n]["by_arm"][a]
            cells.append(f"{100 * e['mean']:>9.3f}%{'  NEVER' if e['present_total'] == 0 else '':<8}")
        lines.append(f"{n:{w}}" + "".join(f"{c:>24}" for c in cells))
    lines.append("")
    lines.append("metrics (mean per policy for p:*, per input for i:* and s:*; max over reps in brackets)")
    for i, met in enumerate(metrics):
        lines.append(f"{met['name']:{w}}" + "".join(
            f"{summary['metrics'][met['name']][a]:>14.3f} [{summary['metric_max'][met['name']][a]:>6}]" for a in arms))
    with open(os.path.join(root, "features_table.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")

    # ---- bar plots
    used = set()
    nbar = len(arms)
    for gname, title, pred in GROUPS:
        idxs = [i for i, n in enumerate(names) if pred(n) and i not in used]
        used.update(idxs)
        for page, lo in enumerate(range(0, len(idxs), PER_PAGE)):
            chunk = idxs[lo:lo + PER_PAGE]
            h = max(3.0, 0.16 * nbar * len(chunk) + 1.6)
            fig, ax = plt.subplots(figsize=(11, h))
            floor = 1e-4  # percent; zero is drawn as an x at the left edge
            for k, f in enumerate(chunk):
                n = names[f]
                for j, a in enumerate(arms):
                    e = summary["features"][n]["by_arm"][a]
                    y = k + (j - (nbar - 1) / 2) * (0.8 / nbar)
                    m, lo_, hi_ = 100 * e["mean"], 100 * e["lo"], 100 * e["hi"]
                    if e["present_total"] == 0:
                        ax.plot([floor], [y], "x", color="red", ms=5, zorder=5)
                    else:
                        ax.barh(y, max(m, floor) - floor, left=floor, height=0.8 / nbar, color=colors[a], zorder=2,
                                label=a if k == 0 else None)
                        ax.plot([max(lo_, floor), max(hi_, floor)], [y, y], color="black", lw=0.7, zorder=3)
            ax.set_xscale("log")
            ax.set_xlim(floor, 130)
            ax.set_yticks(range(len(chunk)))
            ax.set_yticklabels([names[f] for f in chunk], fontsize=7)
            for tl, f in zip(ax.get_yticklabels(), chunk):
                if any(names[f] in never[a] for a in arms):
                    tl.set_color("red")
            ax.set_ylim(-0.6, len(chunk) - 0.4)
            ax.invert_yaxis()
            unit = "per policy" if all(kinds[f] == "p" for f in chunk) else "per policy (p:, etc.) / per input (i:, s:)"
            ax.set_xlabel(f"incidence, % ({unit}); mean over reps, 95% bootstrap CI; red x = never produced")
            ax.set_title(f"{title}" + (f" (page {page + 1})" if len(idxs) > PER_PAGE else ""), fontsize=10)
            ax.grid(axis="x", alpha=0.3, zorder=0)
            handles = [plt.Rectangle((0, 0), 1, 1, color=colors[a]) for a in arms]
            ax.legend(handles, [f"{a} (n={reps})" for a in arms], fontsize=7, loc="lower right")
            fig.tight_layout()
            fig.savefig(os.path.join(root, f"features_{gname}_{page}.png"), dpi=110)
            plt.close(fig)
    # features not matched by a group
    rest = [names[i] for i in range(nf) if i not in used]
    if rest:
        print("WARNING: features not in any plot group:", rest)

    # ---- metrics plot
    fig, axes = plt.subplots(1, 2, figsize=(14, 0.45 * max(len(metrics), 4) + 1.5))
    for ax, side_kind in zip(axes, ("p", "i")):
        mi = [i for i, m in enumerate(metrics) if m["kind"] == side_kind]
        for k, i in enumerate(mi):
            for j, a in enumerate(arms):
                vals = np.nan_to_num(msum[a][:, i])
                m, lo, hi = boot_mean_ci(vals, rng)
                y = k + (j - (nbar - 1) / 2) * (0.8 / nbar)
                ax.barh(y, m, height=0.8 / nbar, color=colors[a], zorder=2)
                ax.plot([lo, hi], [y, y], color="black", lw=0.7, zorder=3)
        ax.set_yticks(range(len(mi)))
        ax.set_yticklabels([metrics[i]["name"] for i in mi], fontsize=8)
        ax.invert_yaxis()
        ax.set_xscale("symlog", linthresh=0.1)
        ax.set_title("per policy (mean)" if side_kind == "p" else "per input (mean)")
        ax.grid(axis="x", alpha=0.3, zorder=0)
    axes[0].legend([plt.Rectangle((0, 0), 1, 1, color=colors[a]) for a in arms], arms, fontsize=7)
    fig.tight_layout()
    fig.savefig(os.path.join(root, "features_metrics.png"), dpi=110)
    plt.close(fig)

    # ---- over time
    sel = [f for f in args.over_time.split(",") if f in names]
    if sel:
        cols = 4
        rows = (len(sel) + cols - 1) // cols
        fig, axes = plt.subplots(rows, cols, figsize=(4.2 * cols, 2.6 * rows), squeeze=False)
        secs = D.run_secs(root)
        tmax = secs or max(D.time_map(root, a, r)[1][-1] for a in arms for r in docs[a])
        grid = np.linspace(0, tmax, 200)
        for ax, n in zip(axes.flat, sel):
            f = names.index(n)
            for a in arms:
                curves = []
                for r in docs[a]:
                    doc = docs[a][r]
                    vc, ts = D.time_map(root, a, r)
                    xs, ys = [], []
                    for blk in doc["windows"]:
                        mid = blk["first_input"] + blk["inputs"] / 2.0
                        xs.append(float(np.interp(mid, vc, ts)))
                        ys.append(100 * incidence(doc, blk)[f])
                    xs, ys = np.array(xs), np.array(ys)
                    ok = ~np.isnan(ys)
                    if ok.sum() == 0:
                        continue
                    c = np.interp(grid, xs[ok], ys[ok])        # before the first / after the last window: its value
                    curves.append(c)
                if not curves:
                    continue
                M = np.array(curves)
                med, lo, hi = D.boot_median_ci(M, rng, 1000)
                ax.plot(grid, med, color=colors[a], lw=1.2, label=a)
                ax.fill_between(grid, lo, hi, color=colors[a], alpha=0.2)
            ax.set_title(n, fontsize=8)
            ax.set_xlabel("s", fontsize=7)
            ax.tick_params(labelsize=7)
            ax.set_ylabel("% " + ("policies" if kinds[f] == "p" else "inputs"), fontsize=7)
            ax.grid(alpha=0.3)
        for ax in list(axes.flat)[len(sel):]:
            ax.axis("off")
        axes.flat[0].legend(fontsize=6)
        fig.tight_layout()
        fig.savefig(os.path.join(root, "features_over_time.png"), dpi=110)
        plt.close(fig)

    print("features: wrote features_summary.json, features_table.txt, features_*.png under", root)
    for a in arms:
        print(f"  never produced by {a}: {len(never[a])} features")


if __name__ == "__main__":
    try:
        main()
    except D.DataError as e:
        sys.exit(f"plot_features.py: {e}")
