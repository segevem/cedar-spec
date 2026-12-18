---
name: dead-operand-dominance
description: "Derived (4.36) policy generator: ~72-79% of nodes are dead to the validator; getTag ~never live; records live 5x below hw. Measured 2026-12-10 via typecheckPolicy typed-tree counts"
---

Measured 2026-12-10 with `cedar-drt-hybrid-multi ophist <seeds> <size>` (CedarHybrid.lean `opHist`,
branch drt/hybrid in ~/pr-stack/cedar-drt436d, uncommitted). Counts ops over `Policy.toExpr` (total)
and over Lean `typecheckPolicy p env`'s TypedExpr per request env (live = what the validator checks;
typeOf drops skipped `ff && x` / `tt || x` operands and keeps only the live `if` branch).
Results in ~/sv3/drt436/ophist/live-sz{8,12,20}.txt.

- size 8: 46.6 nodes/policy, only ~13 checked per env (28%); size 12: 65 nodes, ~13.9 live (21%).
  Extra size goes almost entirely into dead operands.
- live (mean env / best env) vs total, size 8: getTag 0.0001/0.0004 vs 0.057 (essentially never
  live — and the one real validation divergence found, tagNotFound, was in getTag); Record
  0.005/0.015 vs 0.25 (hw Aug total 0.075 → hw still ~5x ahead live); offset 0.002/0.007 vs 0.014
  (hw 0.012); isEmpty 0.003/0.014 vs 0.70.
- UNION over envs (live in ≥1 env, `livePaths`; files union-sz*.txt): size 8: 31.0 of 46.2 nodes
  (67%) live somewhere, 15.2 dead in EVERY env; size 12: 37.6/65.1 (dead-everywhere 27.5); size 20:
  48.0/101.4 (dead-everywhere 53.4). Per-env mean stays ~13-16. So cause 1 (free DeadOperand) grows
  with size; cause 2 (multi-env guards) ≈ 18 nodes/policy at size 8.
- Per-op live-any (size 8) vs total vs hw total: Record 0.018/0.24/0.075 (93% dead everywhere, hw 4x
  ahead live); isEmpty 0.017/0.68/0.0055; getTag 0.001/0.059 (98% dead); offset 0.0078/0.016/0.012
  (sz12 0.020 > hw); GetAttr 0.118/0.79/0.069; datetime 0.22/0.41; HasTag 0.47/0.53 (mostly live).
  Ops hw led on (Record, isEmpty, getTag) are exactly the ones parked in dead operands.
- hw now MEASURED (2026-12-10) on the 1h guided corpus (~/sv3/schemafeat/runs1h/corpus_valtd{1,2},
  decoded by ~/sv3/tmp/hwdump/tool against cedar bdcd6a5c = the run's commit; 177/200 matched the
  original binary exactly; ~15% inputs have try_from-rejected schemas, kept by libFuzzer for
  generator coverage). `cedar-drt-hybrid-multi3 ophist-file` / `ctx <op> file|gen`; results
  ~/sv3/drt436/ophist/hw-corpus1h.txt, ctx-record-{hw,sz8}.txt. hw: 57% valid, 16% impossible,
  23% ill-typed every env, 4% some env. Valid hw: 9.6 nodes, 97% live. Live Record valid-hw 0.081 vs
  ours 0.018 (4.5x; 14x per live node). getTag live in valid hw = 0 (all hw getTag ill-typed).
- Record contexts (per 1000 policies, live): hw nested Record.0 34, GetAttr.0 18.8, If.2 15.7,
  HasAttr.0 4.7, Eq 3.9; ours HasAttr.0 9.75, GetAttr.0 1.4, Eq 1.7, nested 0.25. Our dead
  records sit under Neg/Not/Like/Is/IsEmpty (DeadOperand is untyped). Gap = getAttrRecord (type
  given ⇒ receiver must contain a:ty, likely generate-then-check backtrack) + no nested records.
- union<mean anomaly for hw impossible/ill-typed classes (livePaths bug, unresolved); valid OK.

**Why:** the operator-frequency "we beat hw everywhere" claim was an artifact of counting dead
operands. **How to apply:** compare generators on live (validator-checked) nodes, not total; any
weight tuning must target live positions. Cause investigation: see [[dead-operand-cause]] (todo).
Related: [[run3-operator-frequency]], [[symcc-coverage-differences]], [[multienv-generator-design]].
