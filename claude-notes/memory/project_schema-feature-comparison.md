---
name: schema-feature-comparison
description: "Hand-written vs Specimen F schema features under guided cargo-fuzz (2026-12-02): results in ~/sv3/schemafeat/RESULTS.md, hook DRT_SCHEMA_LOG, guided-F FuzzGen target"
---

Measured the schemas DRT targets actually test (2026-12-02). Results + method: `~/sv3/schemafeat/RESULTS.md`
(raw jsonl logs in runs/, runs1h/, runs1h_guided/, sweep/; tools features.py, windows.py, src/main.rs).

- Hand-written (symcc-term-drt-never-errors, validation-drt-type-directed, guided, 1 h, 2 reps each):
  schemas tiny and still growing at 1 h (libFuzzer len cap ~1300 B): ~2.6 types, optional attrs ~34%,
  entity attrs 6%, action groups 2–6%, multi-env 16–28%, depth≥2 11–13%.
- F seed-driven (size 8 budget 8): flat from minute 0: 6.2 types, optional 99%, entity attrs 78%,
  action groups 72%, multi-env 98%, depth≥2 58%.
- F budget 32 doubles envs (6.7→13.7), nothing else moves; saturates ~14.
- Guided F target `validation-drt-specimen-guided` (Basalt FuzzGen; Lean entry `generateSchemaPoliciesFromBytes`):
  works; same small-input warm-up as hand-written. All instances synthesize at
  `ExceptT Exhaustion (OptionT FuzzGen)` — no re-derivation needed.
- Code on local branch `drt/planc-guided` in ~/pr-stack/cedar-planc-drt (not pushed). The old DRT patch
  is saved at ~/sv3/planc-drt-wip-2026-12-02.patch.

**Why:** the user wanted generator comparisons from instrumented (guided) fuzzing, not random bytes.
**How to apply:** when extending this, reuse the hook and the extractor so the numbers stay comparable,
and note that the 2026-11-03 S3 "hour" logs predate #1074, so they can't be replayed through the current
generator.
- 2026-12-02 variants (1 h each, cov edges): seed F 10900 > plain guided 9880 > normalized 9744 > norm+extend 9659 > extend 9617.
  Normalization (canonical-form custom mutator, the user's preferred design) and extension did NOT beat plain guided or seed F.
  Rewind: no effect in smoke test, dropped. Wasted bytes: schema 1–2%, policies 40–94% (policy generator backtracks heavily).
  Extension-only schemas shrink over the hour (libFuzzer replaces the random tail with real prefix bytes).
  Code: drt/planc-guided 78b9ac6f (searchT, MonoBacktrack sorry — experiment only).
- 2026-12-02 overnight: SymCC never-errors 1 h — F == hw on cedar-policy-symcc lines (F 2061/2088 vs hw 2056/2059 of 6096); raw edge gap is hw's instrumented generator crate.
- perf works only user-space: `-e cpu-clock:u --call-graph=fp --user-callchains` (+ Lean archive built with -fno-omit-frame-pointer, RUSTFLAGS=-Cforce-frame-pointers=yes). DWARF refused (perf_event_paranoid=2; don't change it). Lean guardrail hook blocks `git checkout --` (commit + revert instead).
- FOUND: #1087 spec relation MapContainsPairKey is ambiguous (nextA a≠a' / nextB b≠b' overlap) → derived enumerator 23% of F's CPU. Fix: nextB only same type `⟨a, b'⟩` (disjoint, same relation): hotspot → 0.1%, +19% execs/s, 624 laws intact, 2 one-line proof substs. In scratch ~/pr-stack/cedar-idwrap only; user to decide whether to put it in #1087.
