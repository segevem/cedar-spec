#!/usr/bin/env python3
"""Before/after table of the median final L0..L3 per arm, from the masks_applied.json of two results roots
(before = e.g. the run's own, after = a copy on which levels.sh was run with the falsified masks).
Usage: compare_levels.py BEFORE_ROOT AFTER_ROOT [BEFORE2 AFTER2 ...]  -> markdown on stdout"""
import json
import os
import sys

args = sys.argv[1:]
if len(args) < 2 or len(args) % 2:
    sys.exit(__doc__)
out = []
for before, after in zip(args[0::2], args[1::2]):
    b = json.load(open(os.path.join(before, "masks_applied.json")))
    a = json.load(open(os.path.join(after, "masks_applied.json")))
    out.append(f"## {os.path.basename(os.path.normpath(after))}\n")
    out.append("| arm | headline | L0 | L1 before | L1 after | L2 before | L2 after | L3 before | L3 after | L3 rank before | L3 rank after |")
    out.append("|---|---|---|---|---|---|---|---|---|---|---|")
    arms = list(a["arms"])
    rb = {x: i + 1 for i, x in enumerate(sorted(arms, key=lambda x: -b["arms"][x]["median"]["L3"]))}
    ra = {x: i + 1 for i, x in enumerate(sorted(arms, key=lambda x: -a["arms"][x]["median"]["L3"]))}
    f = lambda v: f"{v:g}"
    for arm in arms:
        mb, ma = b["arms"][arm]["median"], a["arms"][arm]["median"]
        assert mb["L0"] == ma["L0"] and mb["headline"] == ma["headline"], arm
        out.append(f"| {arm} | {f(ma['headline'])} | {f(ma['L0'])} | {f(mb['L1'])} | {f(ma['L1'])} | {f(mb['L2'])} | "
                   f"{f(ma['L2'])} | {f(mb['L3'])} | {f(ma['L3'])} | {rb[arm]} | {ra[arm]} |")
    sb = {k: v.get("mask_in_scope_files") for k, v in b["sizes"]["masks"].items()}
    sa = {k: v.get("mask_in_scope_files") for k, v in a["sizes"]["masks"].items()}
    out.append(f"\nmask lines in scope files, before {sb} -> after {sa}\n")
print("\n".join(out))
