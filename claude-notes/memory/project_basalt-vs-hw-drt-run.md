---
name: basalt-vs-hw-drt-run
description: 2026-11-03 drt-basalt tree (Basalt generator FFI + harness port to 4.35/cedar 4.14) and the 1h 20-rep EC2 comparison vs handwritten guided Rust generator
---

User wants ONLY two arms: the actual Basalt generator (GenTypeEnvB schema + ValidGuidedPolicy over all schema envs, `basalt-multienv`, lean_size 8) vs upstream handwritten `validation-drt-type-directed` under cargo-fuzz (guided). TARGET=validation-drt.

Tree: ~/drt-basalt/{cedar-spec (git worktree, branch local/drt-basalt off relational-spec-gen-basalt-on-perf + its uncommitted state), specimen (copy of cedar-basalt-perf + wf-measure DeriveConstrainedProducer fix), basalt (copy of basalt-walk-perf)}; cedar-spec/cedar -> ~/cedar-main (4.14). Relative lake paths. Rust harness = st-drt's, 3-way merged; cedar-policy-generators left upstream.

Link: one archive `cedar-lean/.lake/build/lib/libCedarDrtAll.a` of all 2060 modules CedarFFI reaches (incl. Mathlib) via `cedar-lean-ffi/build_lean_lib.sh` + scripts/ListMods.lean; plus dylib Lake_shared (ImportGraph needs Lake). Builds: CARGO_TARGET_DIR=~/drt-basalt/target.

Findings: GenTypeEnvB names may be non-identifiers (empty etc., for completeness) → ~80% of schemas fail Rust proto decode; fixed by count=0 schema probe in lean_gen.rs refill (LEAN_GEN_NO_SCHEMA_PROBE opts out): 27.6 → ~400 valid/s at sz8 (sz12 only 64/s). ~0.3% policies dropped: extHasAttr with non-identifier attrs. COVERAGE_EXCLUDE_LINES disabled (exclusion files have old-cedar line numbers). Local 60s smoke: basalt 5.6k lines vs hw 4.0k, hw only 18 unique inputs early.

EC2: __EC2_INSTANCE__ c7i.48xlarge us-east-1, launched 2026-11-03 ~21:00Z, ON_FINISH=stop, S3 s3://__S3_BUCKET__/basalt-vs-hw-20reps-3600s-20261103T205935Z/results/ (src under basalt-vs-hw-20261103T205935Z/bootstrap/). Don't terminate without direction.

RESULTS (finished 2026-11-04 01:10Z, instance stopped by ON_FINISH; local copy ~/basalt_vs_hw_1h): 0 DRT violations both arms. Validator lines (raw, no error elision): basalt 5659 [5655,5663] vs hw 6999 [6995,7015]; shared 5659, only-basalt 10, only-hw 1428 — mostly validator error/diagnostics paths, fuzzy_match suggestions, EST conversion, template links (slots), cyclic-TC error. Basalt saturates in ~4 min. 3-paths basalt 4610 vs hw 3816; unique inputs 79% vs 13.6%; nodes/policy 30.9 vs 11.6; throughput 357 vs 451 valid/s. hw rep 19 overshoot (+28.6%) worth only +17 lines (7029 vs 7012 at target). Gotcha: cedar-lean-ffi build.rs rerun-if-changed on missing batteries path made every `cargo fuzz run` rebuild on EC2 (fixed: line removed; hot-fixed via mkdir with old mtime).
