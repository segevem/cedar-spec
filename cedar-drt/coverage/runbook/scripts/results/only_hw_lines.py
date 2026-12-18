#!/usr/bin/env python3
"""Which source lines does one side of the comparison reach that the other never does?

Usage: only_hw_lines.py --root RESULTS_DIR --side-a hw-guided,hw-unguided,hw-welltyped --side-b derived-unguided,derived-guided-normalized,derived-hybrid-normalized
                        [--label-a handwritten --label-b derived] [--target val|symcc] [--cedar-src DIR]
                        [--out only_lines.json] [--top 45] [--list-b-only] [--pair X Y] [--uncovered-scope]

Method. A side's coverage is the UNION, over its arms and reps, of the final covered-line set of every rep
(<arm>/coverage/rep_NN_lines.json.gz: `files` + `ranges[-1].cov` = [file index, line] after the last replay
range = the whole corpus). Then
  * only-A = union(A) - union(B), reported in total and PARTITIONED by the feature masks (masks/M_error|template|annotation.tsv,
    the static candidate lines of each feature) and by the scope file: "residual" = in scope and in no mask, i.e. a line the
    headline L3 coverage counts that B never reaches. The residual is then grouped by file and by enclosing function (the nearest
    `fn` above the line in the Cedar source, --cedar-src, default <repo>/cedar), and, for the validator target, sorted into
    categories (error-message code, type equality/ordering, least upper bound, rbac/action scope checks, templates and
    slots, typechecker failure/partial-mode branches, misc) with how many are also reached by a WELL-TYPED arm (--valid-arm,
    default hw-welltyped): those are reachable by valid inputs, the rest only through ill-typed ones.
  * --list-b-only: the same in the other direction, printing each line with its source text and the arms that cover it.
  * --pair X Y: lines arm X covers and arm Y does not, as ranges with the enclosing function and the text.
  * --uncovered-scope: scope lines that NO arm covers, by file.
Needs fetch_results.sh <root> <dir> summary lines. Writes the line lists to --out (JSON) for further analysis.
Standard library only. Line numbers refer to the Cedar checkout of the run (use the same commit for --cedar-src).
"""
import argparse
import collections
import glob
import gzip
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
COVERAGE = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
MASKS = os.path.join(COVERAGE, "experiment_scripts", "masks")
FN_RE = re.compile(r"\s*(?:pub(?:\([a-z]+\))?\s+)?(?:const\s+)?(?:async\s+)?fn\s+(\w+)")


def load_mask(name):
    d = {}
    with open(os.path.join(MASKS, f"M_{name}.tsv")) as f:
        for l in f:
            a = l.rstrip("\n").split("\t")
            d[(a[0], int(a[1]))] = (a[2] if len(a) > 2 else "", a[3] if len(a) > 3 else "")
    return d


def load_scope(path):
    s = {}
    with open(path) as f:
        for l in f:
            a = l.rstrip("\n").split("\t")
            s[(a[0], int(a[1]))] = a[2] if len(a) > 2 else ""
    return s


def arm_union(root, arm):
    U = set()
    fs = glob.glob(os.path.join(root, arm, "coverage", "rep_*_lines.json.gz"))
    if not fs:
        sys.exit(f"no coverage/rep_*_lines.json.gz for arm {arm} under {root} (fetch_results.sh ... lines)")
    for f in fs:
        j = json.load(gzip.open(f, "rt"))
        files = j["files"]
        for fi, ln in j["ranges"][-1]["cov"]:
            U.add((files[fi], ln))
    return U


class Src:
    def __init__(self, base):
        self.base, self.cache = base, {}

    def lines(self, f):
        if f not in self.cache:
            p = os.path.join(self.base, f)
            self.cache[f] = open(p).read().split("\n") if os.path.isfile(p) else None
        return self.cache[f]

    def fn(self, f, n):
        s = self.lines(f)
        if s is None:
            return "?"
        for i in range(min(n, len(s)) - 1, -1, -1):
            m = FN_RE.match(s[i])
            if m:
                return m.group(1)
        return "?"

    def text(self, f, n, width=90):
        s = self.lines(f)
        return s[n - 1].strip()[:width] if s and n - 1 < len(s) else ""


def validator_category(f, g):
    sf = f.split("src/")[-1]
    if sf == "fuzzy_match.rs" or sf.startswith("validator/diagnostics") or g in ("into_fail", "get_suggested_entity_type"):
        return "A error-message code (suggestions, diagnostics)"
    if sf == "validator/types.rs" and g in ("type_eq", "type_cmp", "attrs_eq", "attrs_cmp", "eq", "cmp", "all_attributes", "all_known_attrs", "keys"):
        return "B type equality/ordering/attribute listing (error text)"
    if sf == "validator/types.rs":
        return "F record/entity least-upper-bound"
    if sf == "validator/rbac.rs":
        return "E action-application / scope checks (warnings)"
    if "slot" in g or g in ("possible_slot_links", "principal_constraint", "resource_constraint", "action_constraint", "is_principal", "is_resource"):
        return "D templates and slots"
    if sf.startswith("validator/typecheck"):
        return "C typechecker branches (failures, slots, partial mode)"
    return "G misc ast/schema/entities"


def ranges(lines):
    out = []
    for f, n in sorted(lines):
        if out and out[-1][0] == f and n - out[-1][2] <= 2:
            out[-1][2] = n
        else:
            out.append([f, n, n])
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", required=True)
    ap.add_argument("--side-a", required=True)
    ap.add_argument("--side-b", required=True)
    ap.add_argument("--label-a", default="A")
    ap.add_argument("--label-b", default="B")
    ap.add_argument("--target", choices=["val", "symcc"], default="val")
    ap.add_argument("--cedar-src", default=os.environ.get("CEDAR_SRC") or os.path.normpath(os.path.join(COVERAGE, "..", "..", "cedar")))
    ap.add_argument("--valid-arm", default="hw-welltyped")
    ap.add_argument("--out", default=None)
    ap.add_argument("--top", type=int, default=45)
    ap.add_argument("--list-b-only", action="store_true")
    ap.add_argument("--pair", nargs=2, metavar=("X", "Y"))
    ap.add_argument("--uncovered-scope", action="store_true")
    a = ap.parse_args()

    scope = load_scope(os.path.join(MASKS, "scope_validator.tsv" if a.target == "val" else "scope_symcc.tsv"))
    masks = {n: load_mask(n) for n in ("error", "template", "annotation")}
    src = Src(a.cedar_src)
    if src.lines(next(iter(scope))[0]) is None:
        print(f"WARNING: {a.cedar_src} does not hold {next(iter(scope))[0]}: function names and texts will be '?'", file=sys.stderr)
    arms_a, arms_b = a.side_a.split(","), a.side_b.split(",")
    U = {arm: arm_union(a.root, arm) for arm in arms_a + arms_b + ([a.valid_arm] if a.valid_arm not in arms_a + arms_b else [])}
    A = set().union(*[U[x] for x in arms_a]); B = set().union(*[U[x] for x in arms_b])
    S = set(scope)
    print(f"union sizes ({a.label_a} / {a.label_b}): {len(A)} / {len(B)};  in scope: {len(A & S)} / {len(B & S)}")
    onlyA, onlyB = A - B, B - A
    print(f"only {a.label_a}: {len(onlyA)} lines;  only {a.label_b}: {len(onlyB)} lines")

    cls, resid = collections.Counter(), set()
    for x in onlyA:
        tags = [n for n in ("error", "template", "annotation") if x in masks[n]]
        if x in S and not tags:
            resid.add(x); cls["residual (in scope, in no mask)"] += 1
        elif tags:
            cls_key = "+".join(tags) + (" (in scope)" if x in S else " (candidate outside scope)")
            cls[cls_key] += 1
        else:
            cls["neither in scope nor a candidate"] += 1
    print(f"\nonly-{a.label_a} lines by class:")
    for k, v in cls.most_common():
        print(f"  {v:6d}  {k}")
    byf = collections.Counter(f.split("src/")[-1] for f, _ in resid)
    print(f"\nresidual by file (top {a.top}):")
    for f, n in byf.most_common(a.top):
        print(f"  {n:5d}  {f}")
    byfn = collections.Counter((f.split("src/")[-1], src.fn(f, n)) for f, n in resid)
    print(f"\nresidual by enclosing function (top {a.top}):")
    for (f, g), k in byfn.most_common(a.top):
        print(f"  {k:5d}  {f}  {g}")
    summary = {"only_a": sorted(onlyA), "only_b": sorted(onlyB), "residual": sorted(resid), "classes": dict(cls)}
    if a.target == "val" and resid:
        wt = U.get(a.valid_arm, set())
        cc, ccw = collections.Counter(), collections.Counter()
        for f, n in resid:
            c = validator_category(f, src.fn(f, n))
            cc[c] += 1
            ccw[c] += (f, n) in wt
        print(f"\nresidual lines: {len(resid)}; also reached by {a.valid_arm}: {len(resid & wt)}; only through other (ill-typed) inputs: {len(resid - wt)}")
        for k in sorted(cc):
            print(f"  {cc[k]:5d}  (valid-input reachable: {ccw[k]})  {k}")
        summary["categories"] = dict(cc)
    if a.list_b_only:
        print(f"\nlines covered by {a.label_b} and no {a.label_a} arm ({len(onlyB)}):")
        for f, n in sorted(onlyB):
            arms = ",".join(x[:12] for x in arms_b if (f, n) in U[x])
            print(f"  {f.split('src/')[-1]}:{n} {src.fn(f, n)} | {src.text(f, n)} | {arms}")
    if a.pair:
        x, y = a.pair
        for arm in (x, y):
            if arm not in U:
                U[arm] = arm_union(a.root, arm)
        d = U[x] - U[y]
        print(f"\nlines {x} covers and {y} does not: {len(d)}")
        for f, lo, hi in ranges(d):
            t = " ".join(s.strip() for s in (src.lines(f) or [""] * hi)[lo - 1:hi])[:100]
            print(f"  {f.split('src/')[-1]} {lo}-{hi} {src.fn(f, lo)} | {t}")
    if a.uncovered_scope:
        allcov = set().union(*U.values())
        unc = S - allcov
        tot, c = collections.Counter(f.split("src/")[-1] for f, _ in S), collections.Counter(f.split("src/")[-1] for f, _ in unc)
        print(f"\nscope {len(S)} lines; covered by some listed arm {len(S & allcov)}; uncovered {len(unc)}")
        for f, n in c.most_common(14):
            print(f"  {n:4d} uncovered of {tot[f]:4d}  {f}")
    if a.out:
        json.dump(summary, open(a.out, "w"))
        print("\nwrote", a.out)


if __name__ == "__main__":
    main()
