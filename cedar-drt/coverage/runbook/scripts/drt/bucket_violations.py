#!/usr/bin/env python3
"""Bucket saved validation violations by what Lean said and what Rust said (reads the viol_*.json message files).

Usage: bucket_violations.py <dir> [--limit 20]
Each viol_*.json (written by the fuzz target / collect: {pid, violation_number, target, message}) has a message with
"Mismatch for Policies: ... Schema: ... cedar-policy response: <Rust errors> Test engine response: <Lean answer>".
Prints (1) a count per (Lean verdict, first Rust error line) with `` `...` `` spans folded, (2) per arm/rep counts when
the path has the layout .../<arm>/collect/rep_NN/violations/, (3) how many violations contain the bare `action`
variable in a condition (the known action-spelling divergence needs it: Lean accepts, Rust rejects).
Use classify_violations.sh for the authoritative classification (it re-runs both validators); this is the quick
look at a directory.
"""
import collections
import glob
import json
import os
import re
import sys


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    if not args:
        sys.exit(__doc__)
    files = sorted(f for d in args for f in glob.glob(os.path.join(d, "**", "viol_*.json"), recursive=True))
    if not files:
        sys.exit("no viol_*.json files")
    verdicts, per_arm = collections.Counter(), collections.Counter()
    with_action = 0
    for f in files:
        m = json.load(open(f)).get("message", "")
        i, j = m.find("cedar-policy response:"), m.find("Test engine response")
        resp = m[i:j] if i >= 0 and j > i else ""
        lean = m[j:] if j >= 0 else ""
        first = re.search(r"×\s*(.*)", resp)
        k = first.group(1).strip() if first else "no rust error"
        k = re.sub(r"`[^`]*`", "`…`", k)
        k = re.sub(r"types .* are not compatible", "types … are not compatible", k)[:90]
        lean_v = "lean ok" if "errors: []" in lean else "lean errors"
        verdicts[(lean_v, k)] += 1
        mm = re.search(r"/([^/]+)/(?:collect/)?(rep_\d+)/violations/", f)
        per_arm[f"{mm.group(1)}/{mm.group(2)}" if mm else os.path.dirname(f)] += 1
        pol = m[m.find("Mismatch for Policies:") + 23:m.find("Schema:")]
        body = pol[pol.find("when {"):] if "when {" in pol else pol
        s = re.sub(r'"(?:\\.|[^"\\])*"', '""', body)
        s = re.sub(r'Action::""', "LIT", s)
        if re.search(r'(?<![\w:])action(?![\w:"])', s):
            with_action += 1
    print(f"{len(files)} violations")
    for (lv, k), n in verdicts.most_common():
        print(f"{n:5d}  {lv:12s}  {k}")
    print("per arm/rep:", dict(per_arm.most_common(12)))
    print(f"{with_action} of {len(files)} contain the bare `action` variable in a condition")


if __name__ == "__main__":
    main()
