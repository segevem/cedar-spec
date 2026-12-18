#!/usr/bin/env python3
"""Reading the experiment's per-rep data, for the plots and the CI table.

One place defines where each series lives and what a missing or broken file means. A missing file
is an error (`DataError`), never a zero or another rep's data: a plot made from a silently
substituted series says something the run did not measure.

The files, under `<root>/<arm>/`:

  throughput/rep_NN.json           the PROBE's timeline (no logging, full speed): attempts [format A]
                                   and valid inputs -> seconds. THE TIME AXIS of every
                                   result comes from it (see `time_map`)
  throughput/probe_final_rep_NN.json  the probe's completion record (only a completed probe
                                   writes it): N = its attempts, valid, violations, restarts
  throughput/_fuzz_stats_rep_NN.json  the probe's raw stats, guided arms only          [format B]
  throughput/collect_rep_NN.json   the COLLECT run's own timeline: a DIAGNOSTIC only    [format A]
                                   (its rate vs the probe's is in run_health.json)
  throughput/collect_done_rep_NN.json  the collect's completion marker (attempts >= N)
  throughput/collect_invalid_rep_NN.json  why a collect did not complete (guard, restarts)
  collect/rep_NN/attempt_index.jsonl  one line per corpus batch: inputs, first/last attempt index
  cut/rep_NN.json                  the CUT of the corpus at attempt index <= N (corpus_cut.py):
                                   n_inputs_used, and `points` [[corpus count, attempt index]]
  collect/_fuzz_stats_rep_NN.json  the collect's raw stats, guided arms only           [format B]
  collect/rep_NN/edge_snapshots.json  the collect's raw snapshots, unguided arms       [format C]
  collect/rep_NN/violations/       the Rust-vs-Lean disagreements the run recorded (each: .json message,
                                   .schema.bin, .policies.bin, .replay.bin = corpus framing); the run goes
                                   on after one and the input is NOT in the corpus
  coverage/rep_NN_over_time.json   coverage at the end of each replay range
  analyze/rep_NN.json              diversity metrics (k-paths, unique inputs)
  features/rep_NN.json             feature incidence of the corpus (feature_hist), totals + one block
                                   per window of corpus batches; features/rep_NN.tags.bin is one
                                   validity-tag byte per corpus input (bits listed in the json)
  manifest/rep_NN.json             what the rep has: corpus batch keys in order, counts, files
  coverage/rep_NN_final.profdata   the rep's final merged coverage data (kept; needs the replay binary)
  invalid_reps.json (in <root>)    reps that failed the integrity gate, with the reason

Format A: {"snapshots": [{"elapsed_secs", "valid_count", "attempt_count"}], "counters": {...}, ...}
Format B: {"snapshots": [[elapsed_ms, valid, total]], "valid_count", "total_count", "elapsed_ms",
           "pairs_total", "pairs_compiled"}
Format C: [{"elapsed_secs", "valid", "attempts"}]

A collect runs until its probe's attempt count N; a crashed one is resumed for the attempts that
remain, so a valid rep always covers exactly the attempts 1..N, and its last input maps to (nearly)
the probe's full length. A rep whose cut is not ok (the probe did not complete, the collect hit its
guard, ...) is INVALID: left out and listed. The `counters` of the timelines hold `restarts`,
`wall_ms`, and `violations` / `violations_saved` (see `run_info`).
"""
import json
import os

import numpy as np


class DataError(Exception):
    """A series the plot needs is missing or unreadable. The message names the file."""


def load_json(path):
    if not os.path.isfile(path):
        raise DataError(f"missing {path}")
    try:
        with open(path) as f:
            return json.load(f)
    except ValueError as e:
        raise DataError(f"unreadable {path}: {e}")


def _arrays(doc, path):
    """(elapsed_secs, valid, attempts) arrays, starting at the origin (0, 0, 0), from format A, B or C."""
    snaps = doc.get("snapshots") if isinstance(doc, dict) else doc
    if not snaps:
        raise DataError(f"no snapshots in {path}")
    if isinstance(snaps[0], dict) and "valid_count" in snaps[0]:  # A
        t = [s["elapsed_secs"] for s in snaps]
        v = [s["valid_count"] for s in snaps]
        a = [s["attempt_count"] for s in snaps]
    elif isinstance(snaps[0], dict):  # C
        t = [s["elapsed_secs"] for s in snaps]
        v = [s["valid"] for s in snaps]
        a = [s["attempts"] for s in snaps]
    else:  # B
        t = [s[0] / 1000.0 for s in snaps]
        v = [s[1] for s in snaps]
        a = [s[2] for s in snaps]
    return (np.array([0.0] + t, dtype=float), np.array([0.0] + v, dtype=float),
            np.array([0.0] + a, dtype=float))


def _first(paths):
    for p in paths:
        if os.path.isfile(p):
            return p
    raise DataError("none of these exists: " + ", ".join(paths))


def probe_timeline(root, arm, rep):
    """The probe's (elapsed_secs, valid, attempts), from throughput/rep_NN.json, ending with its
    final counts (the last snapshot can be up to a second before the end)."""
    p = _first([os.path.join(root, arm, "throughput", f"rep_{rep:02d}.json"),
                os.path.join(root, arm, "throughput", f"_fuzz_stats_rep_{rep:02d}.json")])
    doc = load_json(p)
    t, v, a = _arrays(doc, p)
    if isinstance(doc, dict) and "attempt_count" in doc and doc["attempt_count"] > a[-1]:
        t = np.append(t, max(float(doc["elapsed_secs"]), t[-1]))
        v = np.append(v, float(doc["valid_count"]))
        a = np.append(a, float(doc["attempt_count"]))
    return t, v, a


def probe_final(root, arm, rep):
    """The probe's completion record (N = attempts), or DataError if the probe did not complete."""
    return load_json(os.path.join(root, arm, "throughput", f"probe_final_rep_{rep:02d}.json"))


def cut(root, arm, rep):
    """The rep's cut (corpus_cut.py). DataError if it is missing or not ok (the rep is INVALID)."""
    c = load_json(os.path.join(root, arm, "cut", f"rep_{rep:02d}.json"))
    if not c.get("ok"):
        raise DataError(f"{arm} rep {rep}: no valid cut: {c.get('reason')}")
    return c


def collect_done(root, arm, rep):
    """The collect's completion marker, or None."""
    p = os.path.join(root, arm, "throughput", f"collect_done_rep_{rep:02d}.json")
    return load_json(p) if os.path.isfile(p) else None


def collect_timeline(root, arm, rep):
    """The collect run's own (elapsed_secs, valid, attempts): a DIAGNOSTIC (its rate against the
    probe's); the time axis of the results is the probe's (`time_map`)."""
    p = _first([os.path.join(root, arm, "throughput", f"collect_rep_{rep:02d}.json"),
                os.path.join(root, arm, "collect", f"_fuzz_stats_rep_{rep:02d}.json"),
                os.path.join(root, arm, "collect", f"rep_{rep:02d}", "edge_snapshots.json")])
    return _arrays(load_json(p), p)


def run_info(root, arm, rep, source="collect"):
    """What a run did besides make inputs, from its timeline's counters (the same names for every
    arm): {"violations", "violations_saved", "restarts", "wall_secs", "elapsed_secs"}. `violations`
    is the number of Rust-vs-Lean disagreements recorded (the run goes on after one); `restarts`
    how often the fuzzer was restarted after exiting before the time limit; `wall_secs` the actual
    length of the run. Values are None for a run that predates these counters."""
    p = os.path.join(root, arm, "throughput",
                     f"collect_rep_{rep:02d}.json" if source == "collect" else f"rep_{rep:02d}.json")
    if not os.path.isfile(p):
        return {"violations": None, "violations_saved": None, "restarts": None,
                "wall_secs": None, "elapsed_secs": None}
    doc = load_json(p)
    c = doc.get("counters") or {}
    wall = c.get("wall_ms")
    return {"violations": c.get("violations"), "violations_saved": c.get("violations_saved"),
            "restarts": c.get("restarts"),
            "wall_secs": (wall / 1000.0) if wall is not None else None,
            "elapsed_secs": doc.get("elapsed_secs")}


def time_map(root, arm, rep):
    """(corpus_counts, seconds): corpus index -> seconds ON THE PROBE's CLOCK, for THIS rep.

    A corpus count c maps to the attempt index of input c (the cut's `points`, exact at every batch
    end and at the cut), and that attempt index maps to the seconds at which the PROBE of the rep had
    made that many attempts (linear interpolation in the probe's attempts timeline). There is no
    fallback to the collect's own clock; a missing cut or probe timeline is a `DataError`."""
    c = cut(root, arm, rep)
    pts = np.array(c["points"], dtype=float)
    t, _, a = probe_timeline(root, arm, rep)
    return pts[:, 0], np.interp(pts[:, 1], a, t)


def time_map_valid(root, arm, rep):
    """(corpus_counts, seconds) as `time_map`, through the probe's VALID timeline instead (corpus
    count c -> the seconds at which the probe had c valid inputs). A cross-check: for a
    deterministic unguided arm it equals `time_map`."""
    c = cut(root, arm, rep)
    pts = np.array(c["points"], dtype=float)
    t, v, _ = probe_timeline(root, arm, rep)
    return pts[:, 0], np.interp(pts[:, 0], v, t)


def feature_doc(root, arm, rep):
    """The `features/rep_NN.json` of a rep (written by `feature_hist`): feature_names, feature_kinds
    ("p" = counted per policy, "i" = per input), metrics, totals and windows."""
    return load_json(os.path.join(root, arm, "features", f"rep_{rep:02d}.json"))


def feature_tags(root, arm, rep):
    """The rep's validity tags: a uint8 array, one entry per corpus input, in corpus order (the bits
    are listed in `feature_doc(...)["tag_bits"]`)."""
    p = os.path.join(root, arm, "features", f"rep_{rep:02d}.tags.bin")
    if not os.path.isfile(p):
        raise DataError(f"missing {p}")
    return np.fromfile(p, dtype=np.uint8)


def manifest(root):
    p = os.path.join(root, "manifest.json")
    return load_json(p) if os.path.isfile(p) else None


def arm_names(root):
    m = manifest(root)
    if m:
        return [a["name"] for a in m.get("approaches", [])]
    return sorted(d for d in os.listdir(root)
                  if os.path.isdir(os.path.join(root, d, "analyze"))
                  or os.path.isdir(os.path.join(root, d, "throughput")))


def run_secs(root):
    """The run length the arms were given (manifest `run_secs`), or None if unknown."""
    m = manifest(root)
    return float(m["run_secs"]) if m and m.get("run_secs") else None


def invalid_reps(root, arm):
    """{rep: reason} for the reps of `arm` that failed the replay's integrity gate or have no valid
    cut. Those reps have no coverage data and are left out of the plots (and listed in them)."""
    p = os.path.join(root, "invalid_reps.json")
    out = {int(r): why for r, why in load_json(p).get(arm, {}).items()} if os.path.isfile(p) else {}
    cd = os.path.join(root, arm, "cut")
    if os.path.isdir(cd):
        for f in os.listdir(cd):
            if f.startswith("rep_") and f.endswith(".json"):
                c = load_json(os.path.join(cd, f))
                if not c.get("ok"):
                    out.setdefault(int(f[4:6]), f"no valid cut: {c.get('reason')}")
    return out


def stopped_early(root, arm, rep, secs, source="collect"):
    """Whether the `source` run of this rep ended early. A probe: before its time limit `secs` (by
    more than max(5 s, 2%)). A collect has no time limit: it ends at N attempts or is INVALID, so a
    valid collect never stopped early (False)."""
    if not secs or source == "collect":
        return False
    t, _, _ = probe_timeline(root, arm, rep)
    return t[-1] < secs - max(5.0, 0.02 * secs)


def boot_median_ci(M, rng, resamples=5000):
    """Per-column median over reps (rows of M) and the 95% bootstrap CI of that median."""
    n = M.shape[0]
    med = np.median(M, axis=0)
    if n <= 1:
        return med, med.copy(), med.copy()
    boot = np.median(M[rng.integers(0, n, size=(resamples, n))], axis=1)
    return med, np.percentile(boot, 2.5, axis=0), np.percentile(boot, 97.5, axis=0)


def coverage_curve(root, arm, reps, key, rng, resamples=5000, strict=False):
    """The coverage-over-time curve of `arm` from its reps' REAL samples only (one per replay range).

    Every rep is cut at the same corpus indexes (the ranges are 1k, 2k, 4k, ... inputs, then a
    constant size), so the k-th sample of every rep is at the same corpus index and its time is that
    rep's time for that index. For each such index we take the median coverage over reps and the
    median time, with the bootstrap CI of the median coverage. A rep that ends before an index (it
    made fewer inputs, or stopped early) contributes its FINAL coverage there: its curve is carried
    forward, not dropped. The last point of each rep (its final coverage, at its own end) is kept:
    it forms the final point of the curve (median over reps).

    Returns a dict, or None if the arm has no rep with coverage:
      x, y, lo, hi   the curve (starting at the origin (0, 0))
      real           a boolean array: True where the point is a real sample (all but the origin)
      n              reps used
      carried        per point, how many reps contributed a carried-forward value
      early          the reps (indexes) that stopped before the run length
      invalid        {rep: reason} reps excluded by the integrity gate
      reps           the reps used
    Raises DataError if a rep that is not listed as invalid lacks its coverage file or timeline.
    `key` is a field of the over-time json (`covered_lines` = the headline, in scope; `covered_lines_all`;
    `covered_lines_L0..L3`, the stacked levels). Without `strict` a point that lacks the key falls back
    to `covered_lines`; with `strict` it is a DataError (use it for the levels).
    """
    secs = run_secs(root)
    bad = invalid_reps(root, arm)
    per_rep = {}
    for rep in range(reps):
        if rep in bad:
            continue
        s = load_json(os.path.join(root, arm, "coverage", f"rep_{rep:02d}_over_time.json"))
        if not s or not all("corpus_idx" in d for d in s):
            raise DataError(f"{arm} rep {rep}: coverage over time has no samples")
        idx = np.array([d["corpus_idx"] for d in s], dtype=float)
        if strict and not all(key in d for d in s):
            raise DataError(f"{arm} rep {rep}: coverage/rep_{rep:02d}_over_time.json has no '{key}' "
                            f"(replay with COVERAGE_SCOPE_FILE, then apply_levels.py)")
        y = np.array([d.get(key, d["covered_lines"]) for d in s], dtype=float)
        vc, ts = time_map(root, arm, rep)
        t = np.interp(idx, vc, ts)
        per_rep[rep] = (idx, t, y)
    if not per_rep:
        return None
    # Samples at the same corpus index across reps (all but each rep's last, which ends at its own count).
    all_idx = sorted({int(i) for idx, _, _ in per_rep.values() for i in idx[:-1]})
    xs, rows, carried = [0.0], [np.zeros(len(per_rep))], [0]
    reps_used = sorted(per_rep)
    for ci in all_idx:
        tv, yv, c = [], [], 0
        for r in reps_used:
            idx, t, y = per_rep[r]
            hit = np.where(idx[:-1] == ci)[0]
            if len(hit):
                tv.append(t[hit[0]]); yv.append(y[hit[0]])
            else:
                yv.append(y[-1]); c += 1     # the rep ended before: carry its final value
        if len(tv) * 2 < len(reps_used):     # fewer than half the reps really sampled here
            continue
        xs.append(float(np.median(tv))); rows.append(np.array(yv)); carried.append(c)
    # final point: each rep's own end
    xs.append(float(np.median([per_rep[r][1][-1] for r in reps_used])))
    rows.append(np.array([per_rep[r][2][-1] for r in reps_used])); carried.append(0)
    M = np.array(rows).T  # reps x points
    med, lo, hi = boot_median_ci(M, rng, resamples)
    early = [r for r in reps_used if stopped_early(root, arm, r, secs)]
    infos = [run_info(root, arm, r) for r in reps_used]
    restarts = sum(i["restarts"] or 0 for i in infos)
    violations = sum(i["violations"] or 0 for i in infos)
    return {"x": np.array(xs), "y": med, "lo": lo, "hi": hi,
            "real": np.array([False] + [True] * (len(xs) - 1)),
            "n": len(reps_used), "carried": carried, "early": early, "invalid": bad,
            "reps": reps_used, "restarts": restarts, "violations": violations}


def label_for(name, curve):
    """Legend text: reps used, how many stopped early, how many were excluded as invalid."""
    s = f"{name} (n={curve['n']}"
    if curve["early"]:
        s += f", {len(curve['early'])} stopped early"
    if curve["invalid"]:
        s += f", {len(curve['invalid'])} INVALID excluded"
    if curve.get("restarts"):
        s += f", {curve['restarts']} fuzzer restarts"
    if curve.get("violations"):
        s += f", {curve['violations']} DRT violations"
    return s + ")"
