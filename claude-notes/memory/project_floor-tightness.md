---
name: project_floor-tightness
description: Floor tightness work (2026-11-30): certified floors built (uncommitted), schema-table floor prototyped and declined by user
---

Floors (`W.floor`, deriveFloors) were loose wherever a rule calls the relation at a non-smaller input (elimination rules: fst, getAttr, ite, ==…): that rule costs ≤1 at every input, capping the floor at 1 (Cedar HasType floors ≈ 0/1).

Built (uncommitted, specimen-stack): **certified floors** — a first floor candidate leaving such rules out, each justified by a lemma `W.floor.cert_i` (W.floor concl ≤ cost + Σ W.floor args) proved by the `floor_cert` tactic (Specimen/FloorCert.lean); floor_close instantiates certs at leaves; certs elaborate with `Elab.async false` (else a failed cert is accepted as sorry); test SpecimenTest/Correctness/Suite/Floors/Certified.lean. Exact on the HT scale model (~/sv3/scale/FloorTight.lean). On Cedar: 11 rules certified (Lub family, CapMerge[1,2], IpAddrTypes, HasTypeRecord/Fields); main HasType floors unchanged because the entity getAttr/getTag schema shortcut is real (candidate is all-or-nothing; per-rule fallback not done).

Prototyped and **declined** ("Lets stick with current"): a schema-table floor (finite inputs' supplied types closed under eliminations, Bellman–Ford per schema). Compiled model bench (~/sv3/tbl): +5 pts success and +4–5% 4-paths only when schemas supply deep types, ~10% slower per success on flat schemas. Also rejected: budgeted/iterative-deepening runtime floors (user: avoid runtime).

**Why:** user wants static, cheap floors; gains of the table approach are conditional on deep attribute types.
**How to apply:** don't revive the table/budget floors unless Cedar's generated schemas turn out to have deeply nested attribute types. Related: [[scheduling-time-totality]].
