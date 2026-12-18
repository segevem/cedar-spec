#!/usr/bin/env python3
"""Input-driven LINE-coverage analysis for the generator comparison.

Distinct from the guided fuzzer's sancov edge coverage: replays each rep's corpus through a
`-C instrument-coverage` build of the code under test (the validator, or for a symcc target the
symbolic compiler) and derives *source line* coverage via llvm-cov, EXCLUDING the harness via
`IGNORE_REGEX`.

REPLAY RANGES. A rep's corpus is S3 objects of 1000 inputs ("batches"), numbered in the order the
inputs were made. The replay is cut into ranges of GROWING size, 1k, 2k, 4k, ... inputs and then a
constant size (`--first-range-inputs`, `--range-cap-inputs`), each replayed by its own process.
Coverage at the end of range k is the merge of ranges 0..k, which is a real sample at the corpus
index where range k ends. The early part of the curve, where coverage rises fastest, is thus
sampled finely and without any extra replay. The last point of a rep is its final coverage.

THE CUT. Only the inputs a rep's collect made at attempt index <= N (N = the probe's attempts) are
replayed: `corpus_cut.py` has written `<arm>/cut/rep_NN.json` (n_inputs_used, ...) before this runs.
The ranges cover the first ceil(n_inputs_used / 1000) batches and the last one stops after input
n_inputs_used (`--replay-take`); the inputs after the cut stay in the corpus, unused.

INTEGRITY GATE (per rep). A rep is VALID only if all of these hold, and otherwise it is marked
INVALID, left out of every result, and listed (printed, and in `<root>/invalid_reps.json` with the
reason; the exit status is then 3):
  * its cut is ok (the probe completed, the collect completed, index/sidecars/marker agree: see
    corpus_cut.py);
  * every planned range produced a profraw and decoded all its entries;
  * the replayed inputs add up to the cut's n_inputs_used exactly;
  * the corpus has exactly the batch objects the collect wrote (`batches_total` of the cut).
Nothing is dropped silently: a range that failed makes the rep INVALID, it does not shorten the curve.

Storage rules:
  * The CORPUS is never stored locally. With --s3-bucket/--s3-root the replay STREAMS it from S3.
  * `.profraw` is only transiently local, then merged and deleted.

Outputs (under `<root>/`):
  * `<approach>/coverage/rep_NN_over_time.json`   coverage at the end of each replay range
  * `<approach>/coverage/rep_NN_gate.json`        the gate's verdict and numbers for the rep
  * `<approach>/coverage/rep_NN_final.profdata`   KEPT: the rep's final merged coverage data
  * `<approach>/coverage/rep_NN_summary.json`     KEPT: llvm-cov export (summary only) of it
  * `coverage_replay.json`                        the replay binary's hash and the filters, to read the profdata
  * `<approach>/analyze/rep_NN.json` gains `source_lines_covered`
  * `invalid_reps.json`                           {approach: {rep: reason}}
  * `coverage_compare.json`                       per-approach totals + every pair's overlap

Instrumented binary (S3 mode needs the `s3` feature too):
  RUSTC_WRAPPER=.../instrument_cedar_only.sh cargo build --release --bin cedar-drt-coverage \
    --features profraw,s3,symcc,specimen-gen --target-dir target_cov
"""
import argparse, gzip, json, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

import scope_masks

# The profraw is now VALIDATION-SCOPED at the source: `ValidationCov` in the collect
# loop resets the LLVM counters right before each `target.run` and folds only that
# delta, so generation / k-path analysis / protobuf decode+encode / schema
# construction (`Schema::try_from`) never appear in the profile at all. That means we
# no longer exclude proto / json_schema / `validator/schema.rs` construction here —
# doing so would now WRONGLY drop *validate-time* schema access (the principals /
# resources / attributes accessors the typechecker uses). This regex only drops what
# is definitionally not the measured target: external deps, the stdlib, tests, and the
# harness crates (which the dynamic scope already keeps out, but belt-and-suspenders).
# Overridable via $COVERAGE_IGNORE_REGEX. Default measures the VALIDATOR (drops
# cedar-policy-symcc). For the SymCC experiment the runner sets COVERAGE_IGNORE_REGEX to a
# regex that KEEPS cedar-policy-symcc (the compiler under test) and instead drops the
# validator crates — matching the flipped INSTRUMENT_CRATES for that run.
IGNORE_REGEX = os.environ.get(
    "COVERAGE_IGNORE_REGEX",
    r"/\.cargo/registry|/rustc/"
    r"|/tests/|/test/|_test\.rs|/test\.rs|test_579"
    r"|/kpath|/cedar-policy-generators/|/cedar-drt/|/cedar-lean-ffi/|cedar-policy-symcc",
)
_IGNORE_RE = re.compile(IGNORE_REGEX)

# LINE-level exclusion on TOP of IGNORE_REGEX: drop specific (file,line) from BOTH
# covered and total, so coverage compares only non-error code. Set
# $COVERAGE_EXCLUDE_LINES to a file of "relpath:line" (relpath = a path suffix like
# cedar-policy-core/src/..). Blank / `#` lines ignored. No-op if the var is unset.
_EXCLUDE = set()
_ex_path = os.environ.get("COVERAGE_EXCLUDE_LINES")
if _ex_path and os.path.exists(_ex_path):
    for _line in open(_ex_path):
        _line = _line.strip()
        if not _line or _line.startswith("#"):
            continue
        _pf, _, _ln = _line.rpartition(":")
        if _pf and _ln.isdigit():
            _EXCLUDE.add((_pf, int(_ln)))

def _excl_norm(p):
    for _a in ("cedar-policy-core/", "cedar-policy-formatter/", "cedar-policy-symcc/", "cedar-policy/"):
        _i = p.find(_a)
        if _i >= 0:
            return p[_i:]
    return p

# IN-SCOPE filter (scope_masks.py): $COVERAGE_SCOPE_FILE names the lines that count. Without it every
# covered line counts, as before. The masks ($COVERAGE_MASK_DIR) are not applied here but as LEVELS
# (L0..L3, `scope_masks.Filters.counts`), next to the headline.
FILTERS = scope_masks.Filters.from_env()


def _legacy_excluded(f, ln):
    """The $COVERAGE_EXCLUDE_LINES elision alone."""
    return bool(_EXCLUDE) and (_excl_norm(f), ln) in _EXCLUDE


def _line_excluded(f, ln):
    """Left out of the headline: outside the scope (when there is one), or in the elision file."""
    return (FILTERS.scoped and not FILTERS.in_scope(f, ln)) or _legacy_excluded(f, ln)

# The oracle the replay drives (passed to cedar-drt-coverage --target). Defaults to
# validation-drt so existing validation runs are unchanged; a symcc run exports
# TARGET=symcc-term-never-errors so the replay drives SymccTermDrt (exercising the symbolic
# compiler, which is the instrumented crate) instead of the validator.
# REPLAY_TARGET overrides it: a VALIDATION run replays through the Rust validator only
# (`rust-only`, run_experiment.sh sets it), because the replay measures cedar-policy-core's
# validator and the Lean side of the comparison hangs the proto replay. The corpus holds only
# inputs the Rust validator accepted, so the oracle's verdict does not matter for coverage.
REPLAY_TARGET = os.environ.get("REPLAY_TARGET") or os.environ.get("TARGET", "validation-drt")

PROFDATA, LLVMCOV = None, None


def demangle(sym):
    """Readable name from a Rust v0/legacy mangled symbol, no external tool."""
    parts = re.findall(r"(\d+)([A-Za-z_][A-Za-z0-9_]*)", sym)
    names = [nm for _, nm in parts if not (nm.startswith("Cs") and len(nm) > 8)]
    return "::".join(names[-4:]) if names else sym


def find_llvm_tools():
    sysroot = subprocess.check_output(["rustc", "--print", "sysroot"]).decode().strip()
    def find(name):
        out = subprocess.check_output(["find", sysroot, "-name", name]).decode().splitlines()
        if not out:
            sys.exit(f"missing {name} (rustup component add llvm-tools-preview)")
        return out[0]
    return find("llvm-profdata"), find("llvm-cov")


def s3_cp(src, dst, recursive=False):
    args = ["aws", "s3", "cp", src, dst, "--quiet"] + (["--recursive"] if recursive else [])
    subprocess.run(args, check=False)


def merge(profraws, out_pd):
    subprocess.run([PROFDATA, "merge", "-sparse", *profraws, "-o", out_pd],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def export(profdata, summary_only, binary):
    # Each approach is analyzed with the binary that PRODUCED its profraw (fused
    # specimen -> cedar-experiment; guided replay -> cedar-drt-coverage). Both link the
    # same cedar-policy compiled the same way, so llvm-cov maps their profraws to the
    # SAME (file,line) source coordinates — directly comparable across binaries.
    args = [LLVMCOV, "export", binary, f"-instr-profile={profdata}",
            "-format=text", f"--ignore-filename-regex={IGNORE_REGEX}"]
    if summary_only:
        args.append("-summary-only")
    out = subprocess.run(args, check=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL).stdout
    return json.loads(out)


def covered_lines_total(profdata, binary):
    d = export(profdata, True, binary)["data"][0]["totals"]["lines"]
    return int(d["covered"])

def raw_cov_set(profdata, binary):
    """The covered REGION-LINES of one profdata: {(file, line)} (a line is covered if a region that
    ran spans it), harness and dependencies dropped by IGNORE_REGEX. File names are llvm-cov's
    (absolute); `scope_masks.norm_path` makes them comparable with the scope and mask files."""
    data = export(profdata, False, binary)["data"][0]
    cov = set()
    for fn in data.get("functions", []):
        files = fn.get("filenames", [])
        for r in fn.get("regions", []):
            ls, le, count, fid = r[0], r[2], r[4], r[5]
            if count > 0 and fid < len(files) and not _IGNORE_RE.search(files[fid]):
                for ln in range(ls, le + 1):
                    cov.add((files[fid], ln))
    return cov


def count_fields(cov):
    """The numbers of one covered set, as fields of an over-time point:
      covered_lines       the HEADLINE: covered and in scope (== covered_lines_all without a scope)
      covered_lines_all   every covered line (IGNORE_REGEX applied), unscoped
      covered_lines_excl  the headline without the lines of $COVERAGE_EXCLUDE_LINES (legacy elision)
      covered_lines_L0..L3, removed_<feature>   the stacked levels (with a scope; see scope_masks.py)"""
    c = FILTERS.counts(cov)
    out = {"covered_lines": c["headline"], "covered_lines_all": c["all"],
           "covered_lines_excl": sum(1 for (ff, ln) in cov if not _line_excluded(ff, ln))}
    if "L0" in c:
        for i in range(4):
            out[f"covered_lines_L{i}"] = c[f"L{i}"]
        for ft, v in c["removed"].items():
            out[f"removed_{ft}"] = v
    return out


def covered_counts(profdata, binary):
    """(raw, excluded) covered REGION-LINE counts, kept for cov_early.py: raw = every covered line,
    excluded = the headline (in scope, minus the elision file)."""
    f = count_fields(raw_cov_set(profdata, binary))
    return f["covered_lines_all"], f["covered_lines_excl"]


def covered_line_set_by_function(profdata, binary):
    """{function: set((file,line))} covered (region ExecutionCount>0 spans its lines).

    NOTE: `llvm-cov export --ignore-filename-regex` filters the *totals/files* summary
    but still lists every function (incl. from ignored files), so we re-apply the
    exclusion here per-file — otherwise harness/generator code (e.g. the handwritten
    generator's ExprGenerator) would leak into the set/diff and inflate one side."""
    data = export(profdata, False, binary)["data"][0]
    per_fn = {}
    for fn in data.get("functions", []):
        files = fn.get("filenames", [])
        covered = per_fn.setdefault(fn.get("name", "?"), set())
        for r in fn.get("regions", []):
            ls, _, le, _, count, fid = r[0], r[1], r[2], r[3], r[4], r[5]
            if count > 0 and fid < len(files) and not _IGNORE_RE.search(files[fid]):
                for ln in range(ls, le + 1):
                    if not _line_excluded(files[fid], ln):
                        covered.add((files[fid], ln))
        if not covered:
            per_fn.pop(fn.get("name", "?"), None)
    return per_fn


def module_of(path):
    """Coarse module for a source file: the dir segment right after `src/` (e.g.
    validator, ast, proto, entities), else the parent dir name."""
    parts = path.replace("\\", "/").split("/")
    if "src" in parts:
        i = parts.index("src")
        if i + 2 < len(parts):   # src/<module>/<...>/file.rs
            return parts[i + 1]
        if i + 1 < len(parts):   # src/file.rs
            return parts[i + 1].rsplit(".", 1)[0]
    return parts[-2] if len(parts) >= 2 else "?"


def file_sets(profdata, binary):
    """{file: (covered_line_set, total_line_set)} in REGION-LINES (a line is covered if any
    region over it ran). Harness/out-of-crate files dropped via IGNORE_REGEX."""
    data = export(profdata, False, binary)["data"][0]
    out = {}
    for fn in data.get("functions", []):
        fnames = fn.get("filenames", [])
        for r in fn.get("regions", []):
            ls, le, count, fid = r[0], r[2], r[4], r[5]
            if fid >= len(fnames):
                continue
            f = fnames[fid]
            if _IGNORE_RE.search(f):
                continue
            cov, tot = out.setdefault(f, (set(), set()))
            for ln in range(ls, le + 1):
                if _line_excluded(f, ln):
                    continue
                tot.add(ln)
                if count > 0:
                    cov.add(ln)
    return out


def file_coverage(profdata, binary):
    """{file: {"covered","total","module"}} counts — `total` = every executable region-line
    in the file, so uncovered = total - covered."""
    return {f: {"covered": len(cov), "total": len(tot), "module": module_of(f)}
            for f, (cov, tot) in file_sets(profdata, binary).items()}


def diff_map_of(spec_profdata, hw_profdata, binary):
    """Per-file DIFFERENTIAL coverage between the specimen union and the handwritten union:
    who reaches each region-line. {file: {only_spec, only_hw, shared, uncovered, total,
    module}} — shows what each approach finds UNIQUELY vs shared vs nobody."""
    ss = file_sets(spec_profdata, binary)
    hs = file_sets(hw_profdata, binary)
    out = {}
    for f in set(ss) | set(hs):
        sc, st = ss.get(f, (set(), set()))
        hc, ht = hs.get(f, (set(), set()))
        total = st | ht
        out[f] = {"only_spec": len(sc - hc), "only_hw": len(hc - sc),
                  "shared": len(sc & hc), "uncovered": len(total - (sc | hc)),
                  "total": len(total), "module": module_of(f)}
    return out


def flat(set_by_fn):
    out = set()
    for s in set_by_fn.values():
        out |= s
    return out


# ----------------------------- replay planning ------------------------------

S3_BATCH_INPUTS = 1000  # inputs per corpus object (BatchUploader in the collect run)


def s3_list_batches(bucket, prefix):
    """Number of corpus batch objects under `prefix` (`.../rep_NN/corpus/`)."""
    out = subprocess.run(["aws", "s3", "ls", f"s3://{bucket}/{prefix}/"], stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE)
    if out.returncode != 0:
        raise RuntimeError(f"aws s3 ls failed for {prefix}: {out.stderr.decode().strip()[:200]}")
    return sum(1 for l in out.stdout.decode().splitlines() if l.split() and l.split()[-1].endswith(".bin"))


def plan_ranges(n_used, unit_inputs, first_inputs, cap_inputs):
    """Cut the first `n_used` inputs (units of `unit_inputs`) into ranges (lo, hi, take) of units:
    the first holds `first_inputs` inputs, each next one twice as many, up to `cap_inputs`, which
    then stays; `take` is the number of inputs to replay from the range (the last range stops at the
    cut, inside its last unit)."""
    n_units = -(-n_used // unit_inputs)
    ranges, lo, size = [], 0, max(1, first_inputs // unit_inputs)
    cap = max(1, cap_inputs // unit_inputs)
    while lo < n_units:
        hi = min(n_units, lo + size)
        ranges.append((lo, hi, min(hi * unit_inputs, n_used) - lo * unit_inputs))
        lo, size = hi, min(cap, size * 2)
    return ranges


def load_cut(root, approach, rep):
    """The rep's cut (`<arm>/cut/rep_NN.json`, from corpus_cut.py). Raises with the reason if the
    rep cannot be used."""
    p = os.path.join(root, approach, "cut", f"rep_{rep:02d}.json")
    with open(p) as f:
        cut = json.load(f)
    if not cut.get("ok"):
        raise RuntimeError(cut.get("reason") or "the cut is not ok")
    return cut


def replay_one_range(approach, rep, k, lo, hi, take, s3_bucket, s3_root, root, binary, tmp_root, unit_inputs):
    """Replay the corpus units lo..hi of a rep through the instrumented binary and dump the profraw
    of that range. Returns a dict: the range, the profraw path (None if there is none), the entries
    validated/failed/skipped, the exit code, and the stderr tail on failure. This is the unit of the
    flattened (approach, rep, range) pool."""
    d = os.path.join(tmp_root, f"{approach}_r{rep:02d}_k{k:03d}")
    os.makedirs(d, exist_ok=True)
    env = dict(os.environ, LLVM_PROFILE_FILE=os.path.join(d, "live.profraw"),
               REPLAY_PROFRAW_DIR=d, REPLAY_SNAPSHOTS="0")  # the curve comes from range merges
    if s3_bucket:
        cmd = [binary, "--replay-s3-bucket", s3_bucket,
               "--replay-s3-prefix", f"{s3_root}/{approach}/rep_{rep:02d}",
               "--replay-range", f"{lo}:{hi}", "--target", REPLAY_TARGET]
    else:
        corpus = os.path.join(root, approach, "collect", f"rep_{rep:02d}", "corpus")
        cmd = [binary, "--replay-proto", corpus, "--replay-range", f"{lo}:{hi}", "--target", REPLAY_TARGET]
    cmd += ["--replay-take", str(take)]
    # stderr is kept, and a failed range is retried once (a transient S3 timeout).
    errlog = os.path.join(d, "range_stderr.log")
    last_rc = None
    for _attempt in range(2):
        try:
            with open(errlog, "w") as ef:
                subprocess.run(cmd, env=env, check=True, stdout=subprocess.DEVNULL, stderr=ef)
            last_rc = 0
            break
        except subprocess.CalledProcessError as e:
            last_rc = e.returncode
        except FileNotFoundError:
            last_rc = "binary-not-found"
            break
    res = {"k": k, "lo": lo, "hi": hi, "take": take, "profraw": None, "validated": 0, "failed": 0, "skipped": 0,
           "mismatches": 0, "rc": last_rc, "stderr_tail": ""}
    prof = os.path.join(d, "final.profraw")
    snapf = os.path.join(d, "snapshots.json")
    if os.path.exists(prof) and os.path.isfile(snapf):
        try:
            last = json.load(open(snapf))[-1]
            res.update(profraw=prof, validated=int(last.get("validated", 0)),
                       failed=int(last.get("failed", 0)), skipped=int(last.get("skipped", 0)),
                       mismatches=int(last.get("mismatches", 0)))
        except (ValueError, OSError, IndexError, KeyError):
            pass
    if res["profraw"] is None:
        try:
            res["stderr_tail"] = "".join(open(errlog).readlines()[-3:]).strip().replace("\n", " | ")
        except OSError:
            pass
        print(f"  WARNING: {approach} rep{rep:02d} range {k} [{lo}:{hi}) produced NO profraw "
              f"(exit={last_rc}); the rep will be marked INVALID. stderr: {res['stderr_tail']}", flush=True)
    return res


def gate_rep(ranges_res, n_units, cut):
    """The integrity verdict for a rep: None if valid, else the reason it is INVALID."""
    missing = [r for r in ranges_res if r["profraw"] is None]
    if missing:
        return (f"{len(missing)}/{len(ranges_res)} replay ranges produced no profraw "
                f"(e.g. [{missing[0]['lo']}:{missing[0]['hi']}), exit {missing[0]['rc']})")
    failed = sum(r["failed"] for r in ranges_res)
    if failed:
        return f"{failed} corpus entries failed to decode"
    validated = sum(r["validated"] for r in ranges_res)
    if validated != cut["n_inputs_used"]:
        return f"replayed {validated} inputs but the cut at N={cut['N']} attempts has {cut['n_inputs_used']}"
    if n_units != cut["batches_total"]:
        return f"the corpus has {n_units} objects but the collect wrote {cut['batches_total']} batches"
    return None


def assemble_rep(approach, rep, ranges_res, plan_info, root, binary, keep_dir):
    """Merge a rep's range profraws, in order, into its over-time curve and its final profdata.
    `ranges_res` must have passed the gate. One point per range end: cumulative corpus index,
    coverage (all lines and with the excluded lines left out). Returns
    {rep, final_profdata, final_covered}."""
    ranges_res = sorted(ranges_res, key=lambda r: r["k"])
    series, cum_inputs, have = [], 0, False
    keep_lines = FILTERS.interesting()      # S + the candidate lines: enough to recompute any levels later
    lines_doc = {"files": [], "ranges": []}
    file_idx = {}
    cum_pd = os.path.join(keep_dir, f"{approach}_r{rep:02d}_cum.profdata")
    for r in ranges_res:
        cum_inputs += r["validated"]
        if have:
            merge([cum_pd, r["profraw"]], cum_pd + ".tmp"); os.replace(cum_pd + ".tmp", cum_pd)
        else:
            merge([r["profraw"]], cum_pd); have = True
        cov = raw_cov_set(cum_pd, binary)
        series.append({"snapshot": len(series), "range": [r["lo"], r["hi"]], "corpus_idx": cum_inputs,
                       "elapsed_secs": 0.0, **count_fields(cov), "final": r is ranges_res[-1]})
        if keep_lines is not None:
            kept = sorted({(scope_masks.norm_path(f), ln) for f, ln in cov} & keep_lines)
            lines_doc["ranges"].append({"corpus_idx": cum_inputs, "cov": [
                [file_idx.setdefault(f, len(file_idx)), ln] for f, ln in kept]})
        try:
            os.remove(r["profraw"])  # folded in
        except OSError:
            pass
    final_local = os.path.join(keep_dir, f"{approach}_rep{rep:02d}_final.profdata")
    os.replace(cum_pd, final_local)
    cov_dir = os.path.join(root, approach, "coverage")
    os.makedirs(cov_dir, exist_ok=True)
    # KEEP the rep's final merged coverage data (it is what the later analyses merge and diff), and the
    # llvm-cov summary export (per-file line/region totals; small). Reading the profdata needs the same
    # instrumented replay binary: its hash is in `<root>/coverage_replay.json`.
    shutil.copyfile(final_local, os.path.join(cov_dir, f"rep_{rep:02d}_final.profdata"))
    try:
        with open(os.path.join(cov_dir, f"rep_{rep:02d}_summary.json"), "w") as f:
            json.dump(export(final_local, True, binary), f)
    except subprocess.CalledProcessError as e:
        print(f"  WARNING: llvm-cov summary export failed for {approach} rep{rep:02d}: {e}", flush=True)
    with open(os.path.join(cov_dir, f"rep_{rep:02d}_over_time.json"), "w") as f:
        json.dump(series, f, indent=2)
    if keep_lines is not None:
        # the covered lines of S + the candidates after each range: `apply_levels.py` recomputes the
        # levels from it with other masks (the falsified ones) without a replay
        lines_doc["files"] = [f for f, _ in sorted(file_idx.items(), key=lambda kv: kv[1])]
        with gzip.open(os.path.join(cov_dir, f"rep_{rep:02d}_lines.json.gz"), "wt") as f:
            json.dump(lines_doc, f)
    return {"rep": rep, "final_profdata": final_local, "final_covered": series[-1]["covered_lines"],
            "final_fields": series[-1]}


def compare(per_approach_sets, summary_totals, order):
    """Combine the per-approach (file,line) sets into a cross-approach diff: ONE pair for every two
    approaches (in `order`), named `<left>_vs_<right>`, so that no arm is folded into a union and
    no side is assumed. Every approach was measured on the same oracle (`--target`), so the sets
    are directly comparable."""
    names = [a for a in order if a in per_approach_sets]
    flats = {a: flat(per_approach_sets[a]) for a in names}
    doc = {"units_note": "shared/only_*/jaccard are region-lines; source_lines_covered is accurate executable lines",
           "approaches": {a: {"source_lines_covered": summary_totals.get(a),
                              "covered_region_lines": len(f)} for a, f in flats.items()},
           "pairs": {}}
    for i, left in enumerate(names):
        for right in names[i + 1:]:
            a_by_fn, b_by_fn = per_approach_sets[left], per_approach_sets[right]
            a_set, b_set = flats[left], flats[right]
            inter, union = a_set & b_set, a_set | b_set
            by_fn = {}
            for fn, s in a_by_fn.items():
                oa = len(s - b_set)
                if oa: by_fn.setdefault(fn, {})["only_a"] = oa
            for fn, s in b_by_fn.items():
                ob = len(s - a_set)
                if ob: by_fn.setdefault(fn, {})["only_b"] = ob
            ranked = sorted(by_fn.items(), key=lambda kv: kv[1].get("only_a", 0) + kv[1].get("only_b", 0), reverse=True)
            doc["pairs"][f"{left}_vs_{right}"] = {
                "shared": len(inter), "only_a": len(a_set - b_set), "only_b": len(b_set - a_set),
                "jaccard": (len(inter) / len(union)) if union else 1.0,
                # Store the RAW mangled symbol; demangling happens at PLOT time (rustfilt).
                "by_function": [{"fn": fn, **d} for fn, d in ranked[:50]],
            }
    return doc


def main():
    global PROFDATA, LLVMCOV
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True)
    ap.add_argument("--binary", required=True, help="the instrumented cedar-drt-coverage replay binary (one for all)")
    ap.add_argument("--manifest", default=None, help="manifest.json: the approaches, in order, and their generators")
    ap.add_argument("--reps", type=int, default=20)
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) - 1))
    ap.add_argument("--first-range-inputs", type=int, default=1000,
                    help="inputs in the first replay range; each next range has twice as many")
    ap.add_argument("--range-cap-inputs", type=int, default=64000,
                    help="the range size at which the doubling stops")
    ap.add_argument("--s3-bucket", default=None, help="stream the corpus from S3 (else it is read from local disk)")
    ap.add_argument("--s3-root", default=None, help="S3 root prefix of the corpus (with --s3-bucket)")
    ap.add_argument("--s3-results-root", default=None,
                    help="S3 prefix of the run's results (for the collect timeline when it is not local); "
                         "default <s3-root>/results")
    args = ap.parse_args()
    PROFDATA, LLVMCOV = find_llvm_tools()

    approaches, side_of = [], {}
    if args.manifest and os.path.isfile(args.manifest):
        with open(args.manifest) as f:
            man = json.load(f)
        for e in man.get("approaches", []):
            approaches.append(e["name"])
            # the side of an arm, for the two union maps of the treemaps: by generator, not by mode
            side_of[e["name"]] = "derived" if str(e.get("generator", "")).startswith("lean") else "handwritten"
    else:
        sys.exit("ERROR: --manifest is required: it names the approaches")
    print("approaches:", approaches)
    # what the kept profdata files need to be read again: the exact replay binary, and the filters
    import hashlib
    h = hashlib.sha256()
    with open(args.binary, "rb") as bf:
        for chunk in iter(lambda: bf.read(1 << 22), b""):
            h.update(chunk)
    os.makedirs(args.root, exist_ok=True)
    with open(os.path.join(args.root, "coverage_replay.json"), "w") as f:
        json.dump({"binary": os.path.abspath(args.binary), "sha256": h.hexdigest(), "target": REPLAY_TARGET,
                   "ignore_regex": IGNORE_REGEX, "exclude_lines_file": os.environ.get("COVERAGE_EXCLUDE_LINES"),
                   "exclude_lines": len(_EXCLUDE), "scope_masks": FILTERS.sizes()}, f, indent=1)

    unit_inputs = S3_BATCH_INPUTS  # local and S3 corpora alike are batches of 1000
    results_root = args.s3_results_root or (f"{args.s3_root}/results" if args.s3_root else None)
    keep_dir = tempfile.mkdtemp(prefix="cov_finals_")
    invalid = {}   # approach -> {rep: reason}
    rep_results = {a: [] for a in approaches}
    try:
        # PLAN: for every (approach, rep) its corpus size, collect valid count, and replay ranges.
        plans = {}
        for a in approaches:
            for r in range(args.reps):
                try:
                    cut = load_cut(args.root, a, r)
                    if args.s3_bucket:
                        n_units = s3_list_batches(args.s3_bucket, f"{args.s3_root}/{a}/rep_{r:02d}/corpus")
                    else:
                        cdir = os.path.join(args.root, a, "collect", f"rep_{r:02d}", "corpus")
                        n_units = len([f for f in os.listdir(cdir) if f.endswith(".bin")]) if os.path.isdir(cdir) else 0
                except (OSError, ValueError, KeyError, RuntimeError) as e:
                    invalid.setdefault(a, {})[r] = f"cannot plan the replay: {e}"
                    continue
                plans[(a, r)] = {"cut": cut, "n_units": n_units,
                                 "ranges": plan_ranges(cut["n_inputs_used"], unit_inputs, args.first_range_inputs,
                                                       args.range_cap_inputs)}
        tasks = [(a, r, k, lo, hi, take) for (a, r), p in plans.items() for k, (lo, hi, take) in enumerate(p["ranges"])]
        # Interleave so that every rep progresses (the long ranges are the last of each rep).
        tasks.sort(key=lambda t: (t[2], t[0], t[1]))
        print(f"replaying {len(tasks)} ranges of {len(plans)} reps "
              f"({len(approaches)} approaches x {args.reps} reps) on {args.jobs} workers")
        by_rep = {}
        with ThreadPoolExecutor(max_workers=args.jobs) as ex:
            futs = [ex.submit(replay_one_range, a, r, k, lo, hi, take, args.s3_bucket, args.s3_root,
                              args.root, args.binary, keep_dir, unit_inputs) for (a, r, k, lo, hi, take) in tasks]
            for (a, r, *_), f in zip(tasks, futs):
                by_rep.setdefault((a, r), []).append(f.result())

        # GATE, then assemble the valid reps.
        for (a, r), p in plans.items():
            res = by_rep.get((a, r), [])
            c = p["cut"]
            reason = gate_rep(res, p["n_units"], c) if res else \
                (f"no input to replay (the cut at N={c['N']} attempts holds {c['n_inputs_used']})")
            cov_dir = os.path.join(args.root, a, "coverage")
            os.makedirs(cov_dir, exist_ok=True)
            gate_doc = {"ok": reason is None, "reason": reason,
                        "N": c["N"], "n_inputs_used": c["n_inputs_used"], "n_inputs_total": c["n_inputs_total"],
                        "attempts_at_last_used_input": c["attempts_at_last_used_input"],
                        "batches_total": c["batches_total"],
                        "n_units": p["n_units"], "unit_inputs": unit_inputs,
                        "ranges": [[x["lo"], x["hi"]] for x in sorted(res, key=lambda x: x["k"])],
                        "validated": sum(x["validated"] for x in res),
                        "skipped_on_replay": sum(x["skipped"] for x in res),
                        "mismatches": sum(x["mismatches"] for x in res)}
            with open(os.path.join(cov_dir, f"rep_{r:02d}_gate.json"), "w") as f:
                json.dump(gate_doc, f, indent=2)
            if gate_doc["mismatches"]:
                print(f"  !!! {a} rep{r:02d}: {gate_doc['mismatches']} Rust/Lean DRT MISMATCHES on replay")
            if reason is not None:
                invalid.setdefault(a, {})[r] = reason
                continue
            rep_results[a].append(assemble_rep(a, r, res, p, args.root, args.binary, keep_dir))

        # PER APPROACH: the union over its valid reps; stamp each rep's coverage into its analyze json.
        per_approach_sets, summary_totals, approach_merged, union_fields = {}, {}, {}, {}
        for approach in approaches:
            results = sorted(rep_results.get(approach, []), key=lambda x: x["rep"])
            if not results:
                print(f"  {approach}: NO valid reps"); continue
            merged = os.path.join(keep_dir, f"{approach}_merged.profdata")
            have = False
            for r in results:
                fp = r["final_profdata"]
                if have:
                    merge([merged, fp], merged + ".tmp"); os.replace(merged + ".tmp", merged)
                else:
                    merge([fp], merged); have = True
                os.remove(fp)
            approach_merged[approach] = merged
            per_approach_sets[approach] = covered_line_set_by_function(merged, args.binary)
            summary_totals[approach] = covered_lines_total(merged, args.binary)
            union_fields[approach] = count_fields(raw_cov_set(merged, args.binary))
            print(f"  {approach}: {len(results)} valid reps, union covered lines = {summary_totals[approach]}")
            for r in results:
                p = os.path.join(args.root, approach, "analyze", f"rep_{r['rep']:02d}.json")
                if not os.path.exists(p):
                    print(f"  WARNING: {p} is missing; the rep's coverage is not stamped into it")
                    continue
                with open(p) as f: rec = json.load(f)
                rec["source_lines_covered"] = r["final_covered"]       # the headline (scoped)
                ff = r["final_fields"]
                rec["source_lines_covered_all"] = ff["covered_lines_all"]
                for k, v in ff.items():
                    if k.startswith("covered_lines_L"):
                        rec["source_lines_" + k[len("covered_lines_"):]] = v
                    elif k.startswith("removed_"):
                        rec["source_" + k] = v
                with open(p, "w") as f: json.dump(rec, f, indent=2)

        doc = compare(per_approach_sets, summary_totals, approaches)
        for a, ff in union_fields.items():       # the union over reps, headline + all + levels
            doc["approaches"][a]["union_lines"] = ff

        # Per-file coverage maps for the treemaps: the union of each SIDE (derived / handwritten).
        def union_profdata(names, tag):
            ms = [approach_merged[a] for a in names if a in approach_merged]
            if not ms:
                return None
            out = os.path.join(keep_dir, f"union_{tag}.profdata")
            merge(ms, out)
            return out
        coverage_map = {}
        spec_up = union_profdata([a for a in approaches if side_of[a] == "derived"], "specimen_union")
        hw_up = union_profdata([a for a in approaches if side_of[a] == "handwritten"], "handwritten_union")
        for tag, up in (("specimen_union", spec_up), ("handwritten_union", hw_up)):
            if up:
                try:
                    coverage_map[tag] = file_coverage(up, args.binary)
                except subprocess.CalledProcessError:
                    pass
        doc["coverage_map"] = coverage_map
        if spec_up and hw_up:
            try:
                doc["diff_map"] = diff_map_of(spec_up, hw_up, args.binary)
            except subprocess.CalledProcessError:
                pass

        os.makedirs(args.root, exist_ok=True)
        with open(os.path.join(args.root, "coverage_compare.json"), "w") as f:
            json.dump(doc, f, indent=2)
        with open(os.path.join(args.root, "invalid_reps.json"), "w") as f:
            json.dump({a: {str(r): why for r, why in rs.items()} for a, rs in invalid.items()}, f, indent=2)
        print("wrote", os.path.join(args.root, "coverage_compare.json"))
        if invalid:
            print("\n!!! INVALID REPS (excluded from every result):")
            for a, rs in invalid.items():
                for r, why in sorted(rs.items()):
                    print(f"    {a} rep{r:02d}: {why}")
            return 3
        return 0
    finally:
        shutil.rmtree(keep_dir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
