#!/usr/bin/env python3
"""In-scope line filter and stacked feature masks for the coverage numbers.

A coverage number is a count of (file, line) pairs, and which pairs count is decided here, in one
place, for `coverage_analyze.py`, `falsify_masks.py`, `apply_levels.py` and the plots.

FILES (TSV, `file<TAB>line<TAB>...`; `#` lines and blanks ignored; also `file:line`):

  scope_<target>.tsv   the IN-SCOPE lines S: the code the target's call graph reaches (Validator::validate,
                       or the symbolic compiler), minus plumbing (display/serde/proto/...), minus the
                       CANDIDATE sets below. So S and the candidates are disjoint by construction.
  M_annotation.tsv, M_template.tsv, M_error.tsv
                       the CANDIDATE lines of a feature: lines that, by static analysis, only that
                       feature (annotations / policy templates / error paths) can reach. Over-approximate.
                       `falsify_masks.py` removes from a candidate set every line that an input WITHOUT
                       the feature covers; what remains is written as `M_<feature>.falsified.tsv`
                       and is the mask used for the levels.

HEADLINE. The headline coverage of a run is `covered AND in S` (`covered_lines` in the over-time json,
`source_lines_covered` in the CI table). The unscoped count is kept as `covered_lines_all`.

LEVELS. The masks only mean something against a universe that contains the candidate lines, so the
stacked levels use U = S + (the candidate lines of the files that hold in-scope lines):

  L0   covered in U                                  (raw scoped coverage, candidates included)
  L1   L0 minus the annotation mask
  L2   L1 minus the template mask
  L3   L2 minus the error mask                       (what is left: error-free, annotation-free, static)

`covered_lines_L0..L3` (over time), `source_lines_L0..L3` (final per rep). A mask is applied as a line
filter, like COVERAGE_EXCLUDE_LINES. The inputs are never dropped, only lines.

PATHS. The files name lines as `<crate>/src/...` relative to the Cedar checkout (`cedar-policy-core/src/ast/expr.rs`).
llvm-cov names them with the absolute path of the checkout the binary was built from, which differs
between machines (`.../cedar-drt-gen/cedar/cedar-policy-core/src/...`), so every name is normalized to the
suffix that starts at the LAST `cedar-policy*/src/` component (`norm_path`). The line numbers are the
ones of the Cedar checkout the harness builds (`./cedar`); the analysis that produced the files ran on an
identical tree.

ENV (read by `Filters.from_env`):
  COVERAGE_SCOPE_FILE   the scope TSV (unset or empty: no scoping, the headline is the unscoped count)
  COVERAGE_MASK_DIR     directory with M_<feature>.tsv (and M_<feature>.falsified.tsv, preferred when there)
  COVERAGE_MASK_<FEATURE> (ANNOTATION|TEMPLATE|ERROR)  one mask file, overriding the directory
  COVERAGE_MASKS=0      ignore the masks (scope only)
"""
import collections
import functools
import os
import re

FEATURES = ("annotation", "template", "error")

_CRATE_RE = re.compile(r"(cedar-policy(?:-[A-Za-z0-9_]+)*)/src/")


@functools.lru_cache(maxsize=None)
def norm_path(p):
    """`<crate>/src/...` from an absolute (or already relative) source path; the path itself if there is
    no `cedar-policy*/src/` component."""
    last = None
    for m in _CRATE_RE.finditer(p):
        last = m
    return p[last.start():] if last else p


def read_lines(path):
    """{(normalized file, line)} from a TSV (`file<TAB>line<TAB>...`) or `file:line` file."""
    out = set()
    with open(path) as f:
        for raw in f:
            s = raw.rstrip("\n")
            if not s.strip() or s.lstrip().startswith("#"):
                continue
            if "\t" in s:
                parts = s.split("\t")
                fn, ln = parts[0], parts[1]
            else:
                fn, _, ln = s.rpartition(":")
            if fn and ln.strip().isdigit():
                out.add((norm_path(fn.strip()), int(ln)))
    return out


def read_rows(path):
    """[(file, line, function, reason)] of a candidate TSV (missing columns are '')."""
    rows = []
    with open(path) as f:
        for raw in f:
            s = raw.rstrip("\n")
            if not s.strip() or s.startswith("#"):
                continue
            p = s.split("\t")
            if len(p) >= 2 and p[1].strip().isdigit():
                rows.append((norm_path(p[0]), int(p[1]), p[2] if len(p) > 2 else "", p[3] if len(p) > 3 else ""))
    return rows


def mask_path(mask_dir, feature):
    """The mask file of a feature in `mask_dir`: the falsified one if there, else the raw candidates."""
    for name in (f"M_{feature}.falsified.tsv", f"M_{feature}.tsv"):
        p = os.path.join(mask_dir, name)
        if os.path.isfile(p):
            return p
    return None


class Filters:
    """Scope S, the masks, and the universe U of the levels. All sets hold normalized (file, line)."""

    def __init__(self, scope=None, masks=None, cands=None, sources=None):
        """`masks`: {feature: the lines removed at its level} (the falsified candidates when there are
        any); `cands`: {feature: the raw candidate lines} (defaults to the masks). The universe U of
        the levels holds S and every candidate line of the files that hold in-scope lines, falsified
        or not: a falsified candidate is in-scope code, it is just not removed."""
        self.scope = scope                     # set or None (no scoping)
        self.sources = sources or {}
        self.files = {f for f, _ in scope} if scope is not None else None
        self.masks_all = {k: set(v) for k, v in (masks or {}).items()}
        self.cands_all = {k: set(v) for k, v in (cands if cands is not None else masks or {}).items()}
        for k, v in self.masks_all.items():
            self.cands_all.setdefault(k, set(v))
        # restricted to the files that hold in-scope lines (the universe of the levels)
        self.masks, self.cands = {}, {}
        self.universe = None
        if scope is not None:
            for k, v in self.masks_all.items():
                self.masks[k] = {x for x in v if x[0] in self.files}
            for k, v in self.cands_all.items():
                self.cands[k] = {x for x in v if x[0] in self.files}
            u = set(scope)
            for v in self.cands.values():
                u |= v
            self.universe = u

    @classmethod
    def from_env(cls, env=None):
        env = os.environ if env is None else env
        sp = env.get("COVERAGE_SCOPE_FILE")
        scope, sources = None, {}
        if sp:
            if not os.path.isfile(sp):
                raise FileNotFoundError(f"COVERAGE_SCOPE_FILE={sp} does not exist")
            scope = read_lines(sp)
            sources["scope"] = sp
        masks, cands = {}, {}
        if scope is not None and env.get("COVERAGE_MASKS", "1") != "0":
            md = env.get("COVERAGE_MASK_DIR")
            for ft in FEATURES:
                p = env.get(f"COVERAGE_MASK_{ft.upper()}") or (mask_path(md, ft) if md else None)
                if p:
                    if not os.path.isfile(p):
                        raise FileNotFoundError(f"mask file {p} does not exist")
                    masks[ft] = read_lines(p)
                    sources[ft] = p
                raw = os.path.join(md, f"M_{ft}.tsv") if md else None
                if raw and os.path.isfile(raw):
                    cands[ft] = read_lines(raw)
                    sources[ft + "_candidates"] = raw
        return cls(scope, masks, cands, sources)

    # ------------------------------------------------------------------ line predicates
    @property
    def scoped(self):
        return self.scope is not None

    def in_scope(self, f, ln):
        """Whether the line is in S (always True without a scope)."""
        return self.scope is None or (norm_path(f), ln) in self.scope

    def interesting(self):
        """The lines a per-range lines file must keep so that any levels can be recomputed later:
        S and every candidate line (the files restriction is applied when the levels are computed)."""
        if self.scope is None:
            return None
        s = set(self.scope)
        for v in self.cands_all.values():
            s |= v
        return s

    # ------------------------------------------------------------------ the numbers
    def counts(self, cov, exclude=None):
        """The coverage numbers of one covered set `cov` ({(raw file, line)} or {(normalized file,
        line)}; both are normalized here):

          all            every covered line (IGNORE_REGEX already applied by the caller)
          headline       covered and in S (== all without a scope)
          L0..L3         the levels (only with a scope; masks that are not given remove nothing)
          removed        {feature: lines the mask removes from the previous level}
        """
        c = cov if isinstance(cov, (set, frozenset)) else set(cov)
        n = {(norm_path(f), ln) for f, ln in c}
        out = {"all": len(n)}
        if self.scope is None:
            out["headline"] = len(n)
            return out
        out["headline"] = len(n & self.scope)
        cur = n & self.universe
        out["L0"] = len(cur)
        removed = {}
        for i, ft in enumerate(FEATURES, start=1):
            m = self.masks.get(ft)
            nxt = cur - m if m else cur
            removed[ft] = len(cur) - len(nxt)
            cur = nxt
            out[f"L{i}"] = len(cur)
        out["removed"] = removed
        return out

    def sizes(self):
        """Sizes for the report: S, U, and per mask its lines, its lines in the universe's files."""
        if self.scope is None:
            return {"scope": None}
        d = {"scope_lines": len(self.scope), "scope_files": len(self.files), "universe_lines": len(self.universe),
             "sources": self.sources, "masks": {}}
        by_crate = lambda s: dict(collections.Counter(f.split("/")[0] for f, _ in s))
        for ft in FEATURES:
            if ft in self.cands_all:
                d["masks"][ft] = {"candidates": len(self.cands_all[ft]),
                                  "candidates_in_scope_files": len(self.cands[ft]),
                                  "mask": len(self.masks_all.get(ft, ())),
                                  "mask_in_scope_files": len(self.masks.get(ft, ())),
                                  "mask_by_crate_in_scope_files": by_crate(self.masks.get(ft, ()))}
        return d
