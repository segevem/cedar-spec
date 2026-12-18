---
name: nightly-vs-f-coverage
description: 2026-12-12 same-Cedar replay of the team's 12 h nightly hw corpora vs F — valid-input typecheck coverage ≈ equal; per-feature table; hw extra = error paths
---

Tools: ~/sv3/covcmp (instrumented replay on nightly cedar 9d6290a6; `hw` mode regenerates from corpus bytes, `files` mode
reads F dumps of schema.pb + k.pb), ~/sv3/fops dump-guided/dump-seed (planc-drt FFI; build by sourcing
cedar-lean-ffi/set_env_vars.sh from ~/pr-stack/cedar-planc-drt ROOT, CARGO_TARGET_DIR=~/sv3/fops/target), ~/sv3/validity12h.

typecheck* lines (valid inputs): hw-td 12 h 1080, F guided (runs1h_guided/corpus_Fg!) 1071, F seeds 981; valid-only diff 38 only-hw / 29 only-F.
All-input hw 1306: extra = error branches. PITFALL: runs1h/corpus_F is the SEED target's corpus — don't replay it as guided
(gave trivial policies, false "124 ext-has lines missing" claim, corrected). Feature table (FEAT=1, typed tree per env, valid
policies): getTag 0 hw / 0.09% F guided; hasTag 0.96 / 2.99%; ext-has 1.92 / 0.19%; records + record getAttr hw ahead.
Pass F policies as protobuf, not text (quoted attr names break `has a.b`).

**How to apply:** if asked to improve F coverage, extended-has frequency is the cheapest valid-input gap to close.

**Weakness causes (2026-12-12, ~/sv3/sched: schedules.txt, w_2_6.txt, w_2_5_6.txt, extract.py, weights.py, buckets/).**
(1) Guided-F `in`/`==`/has/like gaps = BYTE EXHAUSTION: past input end FuzzGen reads 0 → first ctor (CondsOver.nil);
guided inputs median 144 B. `extend` variant (runs1h_variants/corpus_ext, dump with `FLAGS=2 fops dump-guided`) matches
seed mix. (2) Real schedule gaps at all sizes: getAttrRecord (receiver free-type then check record+field), record literals
(eqNonLitLub draws both operands free, Lub checked after → no record ==), extHasAttr (ExtHasIf first → attr path free
strings → never matches). Fixes: run extend target; `id` on ExtHasIf a/as; Lub-first eq; RecvPath.
