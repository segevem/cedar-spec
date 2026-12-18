#!/usr/bin/env python3
"""One line per (arm, rep): the probe's attempt count N, where the collect stopped, how much of its
corpus the cut keeps, restarts, Rust-vs-Lean disagreements ("violations"), and the collect's rate
against the probe's.

The collect of a rep has no time limit: it runs until it has made N attempts, N = the probe's
attempts (`throughput/probe_final_rep_NN.json`, written only by a probe that completed). A rep is
DONE when its completion marker (`throughput/collect_done_rep_NN.json`) exists and its cut
(`cut/rep_NN.json`) is ok; otherwise it is INVALID, with the reason (no probe record, the collect
guard was hit, the restarts ran out, ...).

`rate_ratio` = (collect attempts / collect wall seconds) / (probe attempts / probe seconds): how much
slower the collect (logging) ran than the probe; a diagnostic only, the results' time axis is the
probe's. A disagreement is a FINDING, not a failure of the run: the input is saved under
`<arm>/collect/rep_NN/violations/` and is not in the corpus. A restart means a process exited before
its stop (a crash, an out-of-memory, a timeout) and was started again (the probe for the time that
remained, the collect for the attempts that remained).

Writes `<root>/run_health.json` and prints a table.
"""
import argparse
import json
import os
import sys

import rundata as D


def maybe(path):
    return D.load_json(path) if os.path.isfile(path) else None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True)
    ap.add_argument("--reps", type=int, required=True)
    a = ap.parse_args()
    secs = D.run_secs(a.root)
    out = {}
    print(f"\nRUN HEALTH (probe length {secs}s; the collect stops at the probe's attempt count N)")
    print(f"  {'arm':<28} rep   status   N(probe)   collect@stop  used/logged inputs   restarts p/c  "
          f"viol p/c  rate c/p")
    tot_v, n_bad = 0, 0
    fmt = lambda x: "?" if x is None else (f"{x:.2f}" if isinstance(x, float) else str(x))
    for arm in D.arm_names(a.root):
        rows = []
        for rep in range(a.reps):
            rr = f"{rep:02d}"
            tdir = os.path.join(a.root, arm, "throughput")
            pf = maybe(os.path.join(tdir, f"probe_final_rep_{rr}.json"))
            done = maybe(os.path.join(tdir, f"collect_done_rep_{rr}.json"))
            inval = maybe(os.path.join(tdir, f"collect_invalid_rep_{rr}.json"))
            cut = maybe(os.path.join(a.root, arm, "cut", f"rep_{rr}.json"))
            try:
                c = D.run_info(a.root, arm, rep, "collect")
                p = D.run_info(a.root, arm, rep, "probe")
            except D.DataError as e:
                c, p = {}, {}
            vdir = os.path.join(a.root, arm, "collect", f"rep_{rr}", "violations")
            files = len([f for f in os.listdir(vdir) if f.endswith(".replay.bin")]) if os.path.isdir(vdir) else 0
            ok = bool(cut and cut.get("ok"))
            reason = None if ok else ((cut or {}).get("reason") or (inval or {}).get("reason")
                                      or ("no probe completion record" if not pf else
                                          "the collect did not complete" if not done else "not cut yet"))
            src = done or inval or {}
            att_stop = src.get("attempts_at_stop")
            ratio = None
            if att_stop and src.get("wall_secs") and pf and pf.get("attempts") and pf.get("elapsed_secs"):
                ratio = (att_stop / src["wall_secs"]) / (pf["attempts"] / pf["elapsed_secs"])
            row = {"rep": rep, "status": "DONE" if ok else "INVALID", "reason": reason,
                   "N": pf.get("attempts") if pf else None,
                   "probe_valid": pf.get("valid") if pf else None,
                   "probe_violations": pf.get("violations") if pf else None,
                   "probe_restarts": pf.get("restarts") if pf else p.get("restarts"),
                   "probe_elapsed_secs": pf.get("elapsed_secs") if pf else p.get("elapsed_secs"),
                   "collect_attempts_at_stop": att_stop, "collect_overshoot": src.get("overshoot"),
                   "collect_inputs_logged": src.get("inputs_logged"),
                   "collect_restarts": src.get("restarts", c.get("restarts")),
                   "collect_wall_secs": src.get("wall_secs"),
                   "collect_violations": src.get("violations", c.get("violations")),
                   "signal_arrived_secs": src.get("signal_arrived_secs"),
                   "n_inputs_used": cut.get("n_inputs_used") if ok else None,
                   "attempts_at_last_used_input": cut.get("attempts_at_last_used_input") if ok else None,
                   "rate_ratio_collect_over_probe": ratio, "saved_violation_files": files}
            rows.append(row)
            tot_v += (row["collect_violations"] or 0)
            n_bad += not ok
            used = f"{fmt(row['n_inputs_used'])}/{fmt(row['collect_inputs_logged'])}"
            print(f"  {arm:<28} {rr}  {row['status']:<8} {fmt(row['N']):>9}  {fmt(att_stop):>12}  {used:>19}  "
                  f"{fmt(row['probe_restarts'])}/{fmt(row['collect_restarts'])}{'':>10} "
                  f"{fmt(row['probe_violations'])}/{fmt(row['collect_violations'])}  {fmt(ratio)}"
                  + (f"   <- {reason}" if reason else ""))
        out[arm] = rows
    with open(os.path.join(a.root, "run_health.json"), "w") as f:
        json.dump(out, f, indent=1)
    if n_bad:
        print(f"  {n_bad} rep(s) INVALID (left out of every result; reasons above and in invalid_reps.json)")
    if tot_v:
        print(f"  NOTE: {tot_v} Rust/Lean disagreements were recorded in the collect runs. They are real "
              f"findings (not hidden, not run failures): see <arm>/collect/rep_NN/violations/.")


if __name__ == "__main__":
    sys.exit(main())
