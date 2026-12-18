# What was tested (2026-12-18)

Tested against local copies of the 2026-12-18 results (validation and SymCC, 6 arms x 15 reps), read-only S3 listings and
downloads, and dry runs. No S3 write, no EC2/SSM write call, no network change was made while writing these scripts.

| script | how it was tested | result |
|---|---|---|
| `results/summarize.py` | regenerated SUMMARY.md from the downloaded val + symcc trees, diffed with the hand-built one | every table row identical (3-paths/unique-input formatting matched; the getTag trend is now computed, not typed) |
| `results/fetch_results.py/.sh` | `--dry-run` listing of each preset on the validation results prefix with the boto3 backend and the `aws s3 sync --dryrun` backend | `summary` 682 files / 76 MB, `+timelines` 982 / 118 MB, `lines` 90 / 3.3 MB, `features` 90 / 500 MB; both backends select the same files. No download was run |
| `results/plots.sh` | full run on a copy of the validation results (about 100 s) | 18 steps ok incl. CI table, 6 over-time plots, symlog variants, levels, early zoom, compare, 3 treemaps; labels read "valid inputs per second", "covered lines in scope"; feature plots / getTag skipped (inputs not in the copy) |
| `results/early_zoom.py`, `gettag_over_run.py` | run on the validation tree, plots rendered and viewed | ok |
| `results/levels.sh` | run on a copy (backup made, unfalsified masks) | L3 medians equal the SUMMARY (e.g. hw-guided 2594) |
| `results/restamp_analyze.py` | on a copy of the validation tree | 7 of 90 analyze files lacked the stamped keys (derived-guided-normalized); idempotent; the other 83 already equal the recomputed values; `bootstrap_ci.py` then succeeds (it failed before) |
| `results/only_hw_lines.py` | validation tree | 822 only-handwritten lines, 382 residual: identical line lists to the hand-made analysis |
| `results/falsify.sh` + `falsify_masks_parallel.py` | positive control `CONTROL=assume-all-free` on the validation tree with the local replay binary | 101 template and 332 error lines falsified, as in the original control; S3 prefetch path not exercised (no sampling in this control) |
| `analysis/livecount` | built offline in a scratch target dir, ran on an existing test manifest, `agg.py` on the full jsonl | binary output identical to the recorded one; `tables_100.md` reproduced byte for byte |
| `analysis/ext_function_tables.py` | `livecount` and `nightly` modes on the recorded data | ok |
| `drt/classify_violations.sh` | `--selftest` (10 cases) and a saved violation | selftest 0 failures; sample classified `known_action_spelling` |
| `drt/triage_symcc.sh` | existing `triage` binary on the 7 downloaded SymCC violations and the sample | all DIFFER |
| `drt/bucket_violations.py` | on the 87 extend-smoke violations | buckets reproduced |
| `aws/package.sh` | `DRY_RUN=1 LEAN_CACHE=0`: built the tarball locally and verified it | corpus_cut.py, scripts, runbook, repro_val1.rs and the four fuzz targets present |
| `aws/net_up.sh`, `net_down.sh`, `launch_run.sh`, `stop.sh`, `recover_postprocess.sh`, `analysis_bg.sh`, `ssm_run.sh` | dry-run mode (plans printed, nothing sent; `net_down` against a fake state file); payloads generated and `bash -n` checked | ok |
| `aws/status.sh` | read-only against a stopped instance and the S3 listing of the run | ok (state, console tail, 90/90 records) |
| `local/smoke.sh` | plan mode for build and run; `check` on a copy of an earlier local smoke output | ok |

**Not tested** (needs resources that must not be touched here): `net_up.sh`/`net_down.sh`/`stop.sh`/`launch_run.sh` with `CONFIRM=1`;
everything under `aws/remote/` on a real instance (syntax checked only; `static_creds` parsing checked with a fake credentials JSON);
`fetch_results` actual downloads; `falsify.sh` with sampling (S3 prefetch) and the final levels step; `livecount/fetch.py`;
`covcmp_live`, `iir_check` and `symcc_triage` builds (they need the Lean library and, for covcmp_live, a corpus; sources and
Cargo paths were checked up to the dependency build); `local/smoke.sh build|run`; `plots.sh` feature plots.
