#!/usr/bin/env python3
"""Write `<root>/<arm>/manifest/rep_NN.json` for every (arm, rep): a self-contained index of what
the rep has, so that a local streaming reader can fetch exactly what it needs.

Usage: make_manifest.py --root <OUT> [--reps N] [--s3-bucket B --s3-root R [--results-prefix P]]

Each manifest lists
  corpus     where the corpus is (S3 bucket + prefix, or a local directory) and its batches IN ORDER
             (key, inputs, bytes); batch i holds inputs [1000 i, 1000 i + inputs). Object keys are
             `<prefix>/<key>`; for a local corpus of single-entry files a "key" is the range
             "first..last" of the sorted file names grouped into one batch.
  cut        the CUT at the probe's attempt count: N, n_inputs_used (the inputs every result uses),
             n_inputs_total (logged; the rest stay in the corpus unused), attempts_at_last_used_input,
             batches_used/total, and the attempt sidecars' location (`attempts/batch_NNNNNN.bin`,
             u64-le per input) and the index (`collect/rep_NN/attempt_index.jsonl`)
  counts     inputs analyzed (feature_hist), replayed (the gate), cut, logged; `consistent` says
             whether they agree (analyzed == replayed == n_inputs_used, corpus batches == batches_total)
  timeline   the probe's timeline (THE time axis: attempt index -> probe seconds via the cut's
             `points`), the probe's completion record, the collect's marker and own timeline
  features   feature_hist's json and its per-input tag bytes (bit meanings are in the json)
  coverage   the replay's over-time json, gate, kept final profdata and llvm-cov summary, and whether
             the rep passed the integrity gate (`valid`) or why not
  files      every file of this rep under results/<arm>/, with its size, relative to results/<arm>/
and the settings and git commit of the run. Paths are relative to results/<arm>/.
"""
import argparse
import json
import os
import re
import sys

import rundata as D


def size(p):
    try:
        return os.path.getsize(p)
    except OSError:
        return None


def rep_files(arm_dir, rep):
    """All files of this rep under the arm directory (relative path -> size)."""
    pat = re.compile(rf"(^|[/_]){'rep_?' + format(rep, '02d')}([._/]|$)")
    out = {}
    for dp, dn, fn in os.walk(arm_dir):
        rel_dir = os.path.relpath(dp, arm_dir)
        if rel_dir.split(os.sep)[0] in ("manifest",):
            continue
        # the local corpus directory (one file per input) is not listed file by file
        if re.search(rf"collect/rep_{rep:02d}/corpus", rel_dir.replace(os.sep, "/")):
            dn[:] = []
            out[rel_dir.replace(os.sep, "/") + "/"] = sum(1 for _ in os.scandir(dp))
            continue
        for f in fn:
            rel = os.path.normpath(os.path.join(rel_dir, f)).replace(os.sep, "/")
            if pat.search(rel):
                out[rel] = size(os.path.join(dp, f))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True)
    ap.add_argument("--reps", type=int, default=None)
    ap.add_argument("--s3-bucket", default=None)
    ap.add_argument("--s3-root", default=None, help="S3 root of the corpus (the arm's corpus is <root>/<arm>/rep_NN/corpus/)")
    ap.add_argument("--results-prefix", default=None, help="S3 prefix the results are uploaded to (for reference only)")
    args = ap.parse_args()
    root = args.root
    man = D.manifest(root)
    if not man:
        sys.exit(f"no manifest.json under {root}")
    reps = args.reps if args.reps is not None else man["reps"]
    replay = None
    p = os.path.join(root, "coverage_replay.json")
    if os.path.isfile(p):
        replay = json.load(open(p))
    n_written = 0
    inconsistent = []
    for a in man["approaches"]:
        arm = a["name"]
        arm_dir = os.path.join(root, arm)
        os.makedirs(os.path.join(arm_dir, "manifest"), exist_ok=True)
        bad = D.invalid_reps(root, arm)
        for rep in range(reps):
            rr = f"{rep:02d}"
            fj = os.path.join(arm_dir, "features", f"rep_{rr}.json")
            feat = json.load(open(fj)) if os.path.isfile(fj) else None
            def opt(rel):
                q = os.path.join(arm_dir, rel)
                return json.load(open(q)) if os.path.isfile(q) else None
            cut = opt(f"cut/rep_{rr}.json") or {}
            done = opt(f"throughput/collect_done_rep_{rr}.json")
            gate = opt(f"coverage/rep_{rr}_gate.json") or {}
            if args.s3_bucket:
                corpus = {"storage": "s3", "bucket": args.s3_bucket, "prefix": f"{args.s3_root}/{arm}/rep_{rr}/corpus/",
                          "attempts_prefix": f"{args.s3_root}/{arm}/rep_{rr}/attempts/"}
            else:
                corpus = {"storage": "local", "dir": f"collect/rep_{rr}/corpus", "attempts_dir": f"collect/rep_{rr}/attempts"}
            batches = feat["batches"] if feat else None
            n_inputs = sum(b["inputs"] for b in batches) if batches else None
            corpus["batches"] = batches
            n_used = cut.get("n_inputs_used") if cut.get("ok") else None
            checks = [n_inputs is not None and n_inputs == n_used,
                      gate.get("validated") == n_used if gate else None,
                      (gate.get("n_units") == cut.get("batches_total")) if gate else None]
            doc = {
                "arm": arm, "rep": rep, "target": man.get("target"), "git_commit": man.get("git_commit"),
                "generator": a.get("generator"), "strategy": a.get("strategy"), "lean_size": a.get("lean_size"),
                "guided": a.get("guided"), "fuzz_target": a.get("fuzz_target"),
                "rep_seed": a["rep_seeds"][rep] if rep < len(a.get("rep_seeds", [])) else None,
                "libfuzzer_seed": a["libfuzzer_seeds"][rep] if rep < len(a.get("libfuzzer_seeds", [])) else None,
                "run_secs": man.get("run_secs"), "results_s3_prefix": args.results_prefix,
                "corpus": corpus,
                "cut": {k: cut.get(k) for k in ("ok", "reason", "N", "n_inputs_used", "n_inputs_total", "n_inputs_dropped",
                                                "attempts_at_last_used_input", "attempts_at_stop", "batches_used",
                                                "batches_total", "cut_batch")} | {
                           "file": f"cut/rep_{rr}.json", "index": f"collect/rep_{rr}/attempt_index.jsonl"},
                "counts": {"inputs_analyzed": n_inputs, "batches_analyzed": len(batches) if batches else None,
                           "batch_inputs": feat["batch_inputs"] if feat else 1000,
                           "inputs_replayed": gate.get("validated"), "corpus_objects": gate.get("n_units"),
                           "inputs_used": n_used, "inputs_logged": cut.get("n_inputs_total"),
                           "collect_marker_inputs": done.get("inputs_logged") if done else None,
                           "consistent": (all(c for c in checks if c is not None) and checks[0]) if n_used is not None else False},
                "timeline": {"probe": f"throughput/rep_{rr}.json",
                             "probe_final": f"throughput/probe_final_rep_{rr}.json",
                             "collect_done": f"throughput/collect_done_rep_{rr}.json" if done else None,
                             "collect_own": f"throughput/collect_rep_{rr}.json",
                             "note": "the time axis is the PROBE's: input i -> attempt index (cut.points) -> probe seconds (rundata.time_map)"},
                "features": ({"json": f"features/rep_{rr}.json", "tags": feat["tags_file"] and f"features/{feat['tags_file']}",
                              "tag_bytes": size(os.path.join(arm_dir, "features", feat["tags_file"])),
                              "window_batches": feat["window_batches"], "options": feat["options"],
                              "tag_bits": feat["tag_bits"]} if feat else None),
                "coverage": {
                    "valid": rep not in bad, "invalid_reason": bad.get(rep),
                    "over_time": f"coverage/rep_{rr}_over_time.json",
                    "gate": f"coverage/rep_{rr}_gate.json",
                    "final_profdata": f"coverage/rep_{rr}_final.profdata",
                    "final_profdata_bytes": size(os.path.join(arm_dir, "coverage", f"rep_{rr}_final.profdata")),
                    "llvm_cov_summary": f"coverage/rep_{rr}_summary.json",
                    "replay": replay,
                },
                "analyze": f"analyze/rep_{rr}.json" if os.path.isfile(os.path.join(arm_dir, "analyze", f"rep_{rr}.json")) else None,
                "files": rep_files(arm_dir, rep),
            }
            with open(os.path.join(arm_dir, "manifest", f"rep_{rr}.json"), "w") as f:
                json.dump(doc, f, indent=1)
            n_written += 1
            if rep not in bad and not doc["counts"]["consistent"]:
                inconsistent.append(f"{arm} rep{rr}: {doc['counts']}")
    print(f"make_manifest: wrote {n_written} rep manifests under {root}/<arm>/manifest/")
    # The integrity gate across the steps: for every rep that is not INVALID, the inputs analyzed,
    # replayed and cut agree, and the corpus has the batches the collect wrote.
    if inconsistent:
        print(f"!!! INTEGRITY: {len(inconsistent)} valid rep(s) whose counts disagree (corpus vs cut vs manifest):")
        for x in inconsistent:
            print("    " + x)
        return 3
    return 0


if __name__ == "__main__":
    sys.exit(main())
