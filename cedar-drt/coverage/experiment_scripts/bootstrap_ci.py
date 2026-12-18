#!/usr/bin/env python3
"""Bootstrap 95% confidence intervals around the MEDIAN, from repeated runs.

Reads per-rep analysis output written by `cedar-experiment analyze`
(``<root>/<approach>/analyze/rep_NN.json``), and for each approach/metric
computes the median across reps plus a percentile-bootstrap 95% CI around it.

The percentile bootstrap: resample the R per-run values with replacement B
times, take the median of each resample, and report the 2.5th / 97.5th
percentiles of those B medians as the CI. This makes no normality assumption
(appropriate for small R and for the median, which has no clean closed-form SE).

Writes ``<root>/bootstrap_ci.json`` and prints a table.
"""
import argparse
import json
import math
import os
import sys

import numpy as np

import rundata as D

# (key, label, group). The groups say which phase produces a metric: "probe" (the throughput probe),
# "analyze" (the corpus analysis, from the collect), "coverage" (the replay of the corpus). A run
# that did only some phases asks for those groups (`--groups`); a metric of a requested group
# that is missing is an ERROR, not a zero.
PROBE_RATES = [
    # From the probe's counters (the same names for every arm): inputs per second that were tried,
    # that compiled (the valid inputs), and (policy, request env) pairs that compiled.
    ("probe_attempts_per_sec", "attempted inputs/s (probe)"),
    ("probe_valid_per_sec", "valid (compiled) inputs/s (probe)"),
    ("probe_pairs_compiled_per_sec", "compiled (policy, env) pairs/s (probe)"),
    # The probe's totals: N (= the attempts the collect makes), the valid inputs, and the discards
    # (attempts - valid - violations: inputs that were tried but not valid and not a finding).
    ("probe_attempts", "attempts N (probe total, = the collect's stop)"),
    ("probe_valid", "valid inputs (probe total)"),
    ("probe_discards", "discarded attempts (probe: attempts - valid - violations)"),
]
# What a run did besides make inputs (from the timelines' counters, the same names for every arm):
# the Rust-vs-Lean disagreements it recorded, how often its fuzzer was restarted after exiting early,
# and its actual length. A metric that a run predates (no counter) is left out, not zero.
RUN_METRICS = [
    ("collect_violations_per_hour", "DRT violations / hour (collect)"),
    ("collect_violations", "DRT violations (collect, total)"),
    ("collect_restarts", "fuzzer restarts (collect)"),
    ("collect_wall_secs", "actual run length, s (collect)"),
    ("probe_violations_per_hour", "DRT violations / hour (probe)"),
    ("probe_restarts", "fuzzer restarts (probe)"),
    ("probe_wall_secs", "actual run length, s (probe)"),
]
# The stacked coverage levels (scope_masks.py / apply_levels.py): the headline's unscoped count, the
# levels L0..L3 (L0 = scoped coverage with the candidate lines; each next one removes a feature's mask),
# and how many covered lines each mask removed. Only a run replayed with COVERAGE_SCOPE_FILE has them;
# for a run without them the metrics are left out, not zero.
LEVEL_METRICS = [
    ("source_lines_covered_all", "lines covered, unscoped (all)"),
    ("source_lines_L0", "L0: scoped + candidate lines"),
    ("source_lines_L1", "L1: L0 - annotation mask"),
    ("source_lines_L2", "L2: L1 - template mask"),
    ("source_lines_L3", "L3: L2 - error mask (error-free)"),
    ("source_removed_annotation", "lines removed by the annotation mask"),
    ("source_removed_template", "lines removed by the template mask"),
    ("source_removed_error", "lines removed by the error mask"),
]
LEVEL_KEYS = {k for k, _ in LEVEL_METRICS}

METRICS = [
    ("cumulative_3paths", "distinct 3-paths", "analyze"),
    ("cumulative_2paths", "distinct 2-paths", "analyze"),
    ("unique_inputs", "unique inputs", "analyze"),
    ("unique_skeletons", "unique skeletons", "analyze"),
    ("corpus_size", "corpus size (N)", "analyze"),
    ("mean_node_count", "mean nodes/policy", "analyze"),
    (lambda r: 100.0 * r["unique_inputs"] / r["corpus_size"], "unique inputs (%)", "analyze"),
    ("throughput_valid_per_sec", "throughput (valid/s)", "probe"),
] + [(k, lbl, "probe") for k, lbl in PROBE_RATES] + [
    (k, lbl, "probe" if k.startswith("probe") else "analyze") for k, lbl in RUN_METRICS
] + [
    # Input-driven line coverage (harness excluded), stamped into analyze/rep_NN.json by
    # coverage_analyze.py.
    ("source_lines_covered", "lines covered (in scope: the headline)", "coverage"),
] + [(k, lbl, "coverage") for k, lbl in LEVEL_METRICS]


RUN_KEYS = {k for k, _ in RUN_METRICS}


def metric_value(rec, key):
    if callable(key):
        return float(key(rec))
    if rec.get(key) is None:
        raise D.DataError(f"metric {key!r} is missing from {rec.get('_path', 'a rep record')}")
    return float(rec[key])


def metric_name(key):
    return key if isinstance(key, str) else "unique_pct"


def probe_record(root, approach, rep):
    """The probe's rates for one rep, from throughput/rep_NN.json (format A, any arm)."""
    p = os.path.join(root, approach, "throughput", f"rep_{rep:02d}.json")
    doc = D.load_json(p)
    el = float(doc["elapsed_secs"])
    c = doc.get("counters") or {}
    # The totals come from the completion record (only a completed probe has one): a probe that did
    # not complete has no N, and that is an error here, not a zero.
    pf = D.probe_final(root, approach, rep)
    att, val, vio = float(pf["attempts"]), float(pf["valid"]), float(pf.get("violations", 0))
    return {
        "probe_attempts": att, "probe_valid": val, "probe_discards": att - val - vio,
        "throughput_valid_per_sec": float(doc["valid_count"]) / el,
        "probe_valid_per_sec": float(doc["valid_count"]) / el,
        "probe_attempts_per_sec": float(doc["attempt_count"]) / el,
        # Only where the probe counted pairs (the SymCC targets); a validation arm has none.
        "probe_pairs_compiled_per_sec": (float(c["pairs_compiled"]) / el) if c.get("pairs_tried", 0) > 0 else None,
    }


def run_record(root, approach, rep, groups):
    """The run metrics of one rep (`RUN_METRICS`), None where the run has no such counter."""
    out = {}
    for source, grp in (("collect", "analyze"), ("probe", "probe")):
        if grp not in groups and not (source == "collect" and "coverage" in groups):
            continue
        try:
            info = D.run_info(root, approach, rep, source)
        except D.DataError:
            info = {}
        hrs = (info.get("wall_secs") or info.get("elapsed_secs") or 0) / 3600.0
        v = info.get("violations")
        out[f"{source}_violations"] = None if v is None else float(v)
        out[f"{source}_violations_per_hour"] = None if (v is None or hrs <= 0) else v / hrs
        r = info.get("restarts")
        out[f"{source}_restarts"] = None if r is None else float(r)
        w = info.get("wall_secs")
        out[f"{source}_wall_secs"] = w
    return out


def load_reps(root, approach, reps, groups):
    """The per-rep records of `approach` for the requested `groups`. Every rep 0..reps-1 must have
    its files (a missing one is an error), except that reps listed in invalid_reps.json are left
    out of the analyze and coverage groups."""
    bad = D.invalid_reps(root, approach)
    out = []
    for rep in range(reps):
        rec = {}
        # A probe that did not complete has no N: the rep is INVALID (listed by run_health.py).
        if "probe" in groups and not os.path.isfile(
                os.path.join(root, approach, "throughput", f"probe_final_rep_{rep:02d}.json")):
            print(f"  {approach} rep{rep:02d}: the probe did not complete (no probe_final): left out")
            continue
        if "analyze" in groups or "coverage" in groups:
            if rep in bad:
                continue
            p = os.path.join(root, approach, "analyze", f"rep_{rep:02d}.json")
            rec.update(D.load_json(p))
            rec["_path"] = p
            rec.update(run_record(root, approach, rep, groups))
        if "probe" in groups:
            rec.update(probe_record(root, approach, rep))
            rec.update({k: v for k, v in run_record(root, approach, rep, {"probe"}).items() if k.startswith("probe")})
        out.append(rec)
    return out


def bootstrap_median_ci(vals, resamples, rng, alpha=0.05):
    """(median, ci_lo, ci_hi) via percentile bootstrap of the median."""
    vals = np.asarray(vals, dtype=float)
    n = len(vals)
    if n == 0:
        return (float("nan"),) * 3
    med = float(np.median(vals))
    if n == 1:
        return med, med, med
    idx = rng.integers(0, n, size=(resamples, n))
    boot_medians = np.median(vals[idx], axis=1)
    lo = float(np.percentile(boot_medians, 100 * alpha / 2))
    hi = float(np.percentile(boot_medians, 100 * (1 - alpha / 2)))
    return med, lo, hi


def exact_median_ci(vals, alpha=0.05):
    """Distribution-free CI for the median from order statistics.

    Returns (median, ci_lo, ci_hi, achieved_confidence). The interval
    [x_(k), x_(n+1-k)] with k the largest index whose lower Binomial(n, 1/2)
    tail is <= alpha/2 has guaranteed coverage >= 1-alpha (Thompson / sign-test
    interval). Unlike BCa, this is stable for the median at small n. When no k
    reaches the target level, falls back to [min, max] and reports the
    (lower) confidence actually achieved.
    """
    x = np.sort(np.asarray(vals, dtype=float))
    n = len(x)
    if n == 0:
        return (float("nan"),) * 3 + (float("nan"),)
    med = float(np.median(x))
    if n == 1:
        return med, med, med, 0.0

    def binom_cdf(k, n):  # P(X <= k), X ~ Binomial(n, 1/2)
        return sum(math.comb(n, i) for i in range(0, k + 1)) / (2 ** n)

    k = 0
    for kk in range(1, n // 2 + 1):
        if binom_cdf(kk - 1, n) <= alpha / 2:
            k = kk
        else:
            break
    if k == 0:  # cannot reach 1-alpha; widest interval is [min, max]
        conf = 1.0 - 2 * binom_cdf(0, n)  # excludes only the two extreme tails
        return med, float(x[0]), float(x[-1]), conf
    conf = 1.0 - 2 * binom_cdf(k - 1, n)
    return med, float(x[k - 1]), float(x[n - k]), conf


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True, help="experiment output root")
    ap.add_argument("--reps", type=int, required=True)
    ap.add_argument("--resamples", type=int, default=10000)
    ap.add_argument("--names", nargs="+", required=True, help="approach dir names")
    ap.add_argument("--seed", type=int, default=12345, help="bootstrap RNG seed (reproducibility)")
    ap.add_argument("--groups", default="probe,analyze,coverage",
                    help="which phases' metrics to report: probe,analyze,coverage (a missing metric "
                         "of a requested group is an error)")
    ap.add_argument("--method", choices=["percentile", "exact", "both"], default="both",
                    help="percentile bootstrap of the median, exact order-statistic "
                         "(distribution-free, best at small n), or both")
    args = ap.parse_args()

    rng = np.random.default_rng(args.seed)
    result = {"resamples": args.resamples, "reps_requested": args.reps,
              "method": args.method, "approaches": {}}

    groups = set(args.groups.split(","))
    metrics = [(k, lbl) for k, lbl, g in METRICS if g in groups]
    for name in args.names:
        try:
            recs = load_reps(args.root, name, args.reps, groups)
            entry = {"reps_found": len(recs), "metrics": {}}
            invalid = D.invalid_reps(args.root, name)
            if invalid:
                entry["invalid_reps"] = invalid
            for key, _label in metrics:
                # The pair rate exists only where the probe counted pairs (the SymCC targets).
                optional = key == "probe_pairs_compiled_per_sec" or key in RUN_KEYS or key in LEVEL_KEYS
                vals = [metric_value(r, key) for r in recs
                        if not (optional and r.get(key) is None)]
                if not vals and optional:
                    continue  # validation arms: no pairs; a run before the counters / the scope: no such metrics
                if not vals:
                    raise D.DataError(f"{name}: no values for {metric_name(key)}")
                m = {"n": len(vals), "values": vals}
                med, lo, hi = bootstrap_median_ci(vals, args.resamples, rng)
                m["median"] = med
                if args.method in ("percentile", "both"):
                    m["ci_lo"], m["ci_hi"] = lo, hi
                if args.method in ("exact", "both"):
                    _, elo, ehi, econf = exact_median_ci(vals)
                    m["exact_ci_lo"], m["exact_ci_hi"], m["exact_conf"] = elo, ehi, econf
                    if args.method == "exact":  # exact is the reported CI
                        m["ci_lo"], m["ci_hi"] = elo, ehi
                entry["metrics"][metric_name(key)] = m
        except D.DataError as e:
            sys.exit(f"ERROR: {e}")
        result["approaches"][name] = entry

    # the scope and the masks the levels used (sizes in lines), from apply_levels.py / the replay
    for src in ("masks_applied.json", "coverage_replay.json"):
        sp = os.path.join(args.root, src)
        if os.path.isfile(sp):
            sz = D.load_json(sp).get("sizes" if src == "masks_applied.json" else "scope_masks")
            if sz and sz.get("scope_lines"):
                result["masks"] = sz
                break
    out_path = os.path.join(args.root, "bootstrap_ci.json")
    with open(out_path, "w") as f:
        json.dump(result, f, indent=2)

    # -------- printed table --------
    hdr = {"percentile": f"percentile bootstrap ({args.resamples} resamples)",
           "exact": "exact order-statistic (distribution-free)",
           "both": f"percentile bootstrap ({args.resamples} resamples)  |  exact order-statistic"}[args.method]
    print(f"\n95% CI around the median — {hdr}\n")
    for key, label in metrics:
        mk = metric_name(key)
        print(f"== {label} ==")
        rows = []
        for name in args.names:
            m = result["approaches"][name]["metrics"].get(mk)
            nfound = result["approaches"][name]["reps_found"]
            if not m or m["n"] == 0:
                rows.append((name, "no data", nfound))
                continue
            txt = f"med {m['median']:.1f}"
            if "ci_lo" in m:
                txt += f"  boot[{m['ci_lo']:.1f}, {m['ci_hi']:.1f}]"
            if "exact_ci_lo" in m:
                txt += f"  exact[{m['exact_ci_lo']:.1f}, {m['exact_ci_hi']:.1f}]@{100*m['exact_conf']:.0f}%"
            rows.append((name, txt, nfound))
        w = max(len(r[0]) for r in rows)
        for nm, txt, nf in rows:
            print(f"  {nm:<{w}}  {txt:<52}  (n={nf})")
        print()

    if args.method in ("exact", "both") and result["approaches"]:
        any_n = next((e["reps_found"] for e in result["approaches"].values()), 0)
        if any_n and any_n < 12:
            print(f"NOTE: only ~{any_n} reps/approach — median CIs are coarse at small n. "
                  f"Raise REPS (>=12) for tighter intervals; the exact CI is the robust small-n choice.\n")

    if result.get("masks"):
        m = result["masks"]
        print(f"scope: {m['scope_lines']} lines in {m['scope_files']} files; universe of the levels {m['universe_lines']}")
        for ft, d in m.get("masks", {}).items():
            print(f"  mask {ft}: {d['candidates']} candidates ({d['candidates_in_scope_files']} in scope files), "
                  f"mask applied {d['mask_in_scope_files']} lines")
        print()
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    sys.exit(main())
