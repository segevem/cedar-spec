---
name: exprgen-derivation-inspection
description: "How to inspect Cedar ExprGen's derived schedules/totality (textOutput 3 rerun, olean constant listing) + findings 2026-12-10 (getAttrRecord generate-then-check, matchTrees skips main gen)"
---

Two ways (2026-12-10, drt436d tree, Specimen 5954cd7 "Lean 4.36"):
- **List compiled constants:** `lake env lean ~/sv3/tmp/inspect/list.lean` (imports
  CedarGen.Relational.ExprGen, prints constants by module; ~1 min). Mode suffix = output indices;
  HasType args 0 decl,1 syn,2 x,3 c,4 env,5 ty,6 cout. `_2_6` main gen, `_2_5_6` gen expr+type,
  `_5_6` inference, `_6` check.
- **Rerun derivation verbosely, outside repo:** copies `~/sv3/tmp/inspect/derive_{plain,hoist}.lean`
  (ExprGen.lean + `specimen.textOutput 3`, `reportTotal true`, `richOutput false`, optional
  `matchTrees true`; `#specimen_prepare_proofs` removed), run from cedar-lean with `lake env lean`.
  ~500 s each, 50k-line output: totality report, "Derived Specs" (schedules per ctor), dependency
  graph, generated code. No `/usr/bin/time` on this box.

Findings:
- getAttrRecord schedule (main gen): `HasType_2_5_6` receiver + its type → `match vrty with record` →
  `GetAttrInRecord_2` picks `a` of type ty → backtrack. getAttrEntity instead enumerates
  `MapContainsAttrs` (ety, rty) from schema first. Explains live `.a` on records 1.4 vs hw 18.8
  per 1000 ([[dead-operand-dominance]]). rty can't go first: optional case needs `c ⊩ x ∋ a`.
- Totality: no HasType mode total; HasType[6]/[5,6] SCC blocked by `TotalFor` for Lub with all three
  outputs (`p.1 ⊔ p.2.1 ⇝ p.2.2`) and `LubCompat` pairs; GetAttrInRecord[0], HasAttrInRecord[0],
  HasAttrOn[1], ExtHasAttrChain[1,7] blocked on MapContains-with-output-map.
- matchTrees: default off, ExprGen doesn't set it. On: main gen `_2_6` and `_2_5_6` UNCHANGED
  (trieBodies falls back: >8× rule repetition, type-unconstrained rules), check/inference modes
  shrink (HasType_6 5099→3891 lines, _5_6 4170→3262). Trie arms still carry redundant
  `if match … then` guards + inner re-match.
