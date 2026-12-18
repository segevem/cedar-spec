---
name: project_genspeed-truncation-finding
description: DistCheck-vs-Plausible gen-speed gap is the size-0 truncation branches (proof-only); without them DistCheck is 3–8% faster and derivation 49 vs 49 s
---

2026-11-12, cedar-l2 measurement branch, compiled tactics, 4 reps each.
- As shipped (truncations on): SplitMix 2.2–2.9% SLOWER than Plausible; derivation 54–55 s vs 47–49 s.
- Temporary Specimen option `specimen.truncationBranches false` (truncationPool returns #[]) in GenSpeedOn only: SplitMix +3.4..+8.0% FASTER; Plausible-RNG bridge −3..0%; derivation 49 vs 49 s. Log ~/pr-stack/ntr_speed_2026-11-12.log. Experiment reverted (package + GenSpeedOn files restored).
- perf profile (as shipped): search machinery ~12.7% vs Plausible ~6.5% (Backtrack.sumWeights allocates `gs.map Prod.fst` every draw; pickDrop rebuilds list; joinLabels/truncations ~1.8%); SplitMix RNG 2% vs StdGen ~8%.
Truncations exist because SGen = ExceptT Exhaustion (OptionT SPMF): proofs need exhaustion vs refutation distinguished at size 0.

