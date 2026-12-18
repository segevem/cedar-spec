#!/usr/bin/env python3
"""Per-extension-function (and per-operator) tables from the live-count tools.

Usage:
  ext_function_tables.py livecount all_100.jsonl           # share of valid policies with >= 1 LIVE call of each extension function, per arm
  ext_function_tables.py per1000  all_100.jsonl            # the same functions per 1000 checked nodes (valid inputs)
  ext_function_tables.py nightly  nightly_live.tsv         # the nightly-corpus table (covcmp_live output), sorted by share

`livecount`/`per1000`: all_100.jsonl is livecount's output (analysis/livecount/run_livecount.sh); rows are
(arm, rep, window early|late, valid/rejected groups). A call is LIVE when the strict validator typechecks that node in some
request environment (dead branches are not counted); "share" = valid policies with a live node in any env / valid policies.
`nightly`: tab-separated `feature, mean live count per policy per env, share of valid policies with >= 1`, header line
`policies N` (covcmp_live with FEAT=1; valid policies only). Prints the share, the per-1000-checked-nodes rate and the mean.
Output is markdown on stdout.
"""
import collections
import json
import sys

PREF = ["derived-unguided", "derived-guided-normalized", "derived-hybrid-normalized", "hw-guided", "hw-unguided", "hw-welltyped"]


def order_arms(arms):
    """The usual arm order first, any other arm after it in the order found."""
    return [a for a in PREF if a in arms] + [a for a in arms if a not in PREF]


def livecount(path, per1000=False):
    rows = [json.loads(l) for l in open(path)]
    arms = []
    for r in rows:
        if r["arm"] not in arms:
            arms.append(r["arm"])
    arms = order_arms(arms)
    sh = [a.replace("derived-", "d-").replace("-normalized", "") for a in arms]
    for win in ("late", "early"):
        A = {a: collections.Counter() for a in arms}
        for r in rows:
            if r["window"] != win:
                continue
            g = r["valid"]
            A[r["arm"]]["pol"] += g["policies_with_env"] if per1000 else g["policies"]
            A[r["arm"]]["nodes"] += g["cnt"].get("nodes", 0)
            src = g["cnt"] if per1000 else g["any"]
            for k, v in src.items():
                if k.startswith("ext:") or k == "ext call":
                    A[r["arm"]][k] += v
        fns = sorted({k for a in arms for k in A[a] if k.startswith("ext:")})
        what = "per 1000 checked nodes" if per1000 else "% of valid policies with >= 1 live call in any env"
        print(f"\n## {win}: {what} (valid policies: " + ", ".join(f"{s} {A[a]['pol'] / 1e6:.2f}M" for s, a in zip(sh, arms)) + ")\n")
        print("| function | " + " | ".join(sh) + " |")
        print("|---|" + "---|" * len(arms))
        order = sorted(fns, key=lambda f: -A[arms[0]][f])
        for f in ["ext call"] + order:
            if per1000:
                cells = [f"{1000 * A[a][f] / max(A[a]['nodes'], 1):.3f}" for a in arms]
            else:
                cells = [f"{100 * A[a][f] / max(A[a]['pol'], 1):.3f}" for a in arms]
            print(f"| {f.replace('ext:', '')} | " + " | ".join(cells) + " |")


def nightly(path):
    rows = [l.rstrip("\n").split("\t") for l in open(path)]
    n = int(rows[0][1])
    R = [(k, float(m), float(a)) for k, m, a in rows[1:]]
    tot = sum(m for _, m, _ in R)
    print(f"valid policies {n}; checked nodes per policy per env {tot:.2f}\n")
    print("| feature | % valid policies with >= 1 checked | per 1000 checked nodes | mean per policy per env |")
    print("|---|---|---|---|")
    for k, m, a in sorted(R, key=lambda x: x[2]):
        print(f"| {k} | {100 * a:.3f}% | {1000 * m / tot:.2f} | {m:.4f} |")


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("livecount", "per1000", "nightly"):
        sys.exit(__doc__)
    {"livecount": livecount, "per1000": lambda p: livecount(p, True), "nightly": nightly}[sys.argv[1]](sys.argv[2])
