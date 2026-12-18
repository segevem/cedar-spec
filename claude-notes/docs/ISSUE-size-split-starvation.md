# Size-split starvation in derived Cedar generators (found 2026-12-18)

Status: diagnosed, NOT fixed. Nothing in Specimen or Cedar has been changed.

## Symptom

- `isInRange` (variadic: an address plus one or more ranges) is generated, but rarely, and
  multi-range calls are rarer still.
- It was first noticed as 0 occurrences in the first 1000 valid inputs of the hybrid/unguided
  SymCC smoke (size 8). In the same sample `ip` was 26, `isLoopback` 14 and `isIpv4` 5.
- A coverage replay against the 12 h nightly corpus also showed it. Rust `typecheck.rs:2482`
  (`Left(arg) => (arg, arg_tys.last().unwrap())`, the variadic extra-argument branch) is covered
  by handwritten inputs only.

Counts (budget 8, count 4; "seed" = unguided `generate_schema_policies`, "bytes" =
`generate_schema_policies_from_bytes` on random 65536-byte buffers; calls in dead branches excluded):

| mode | size | policies | `ip(..)` calls | isInRange 1 range | 2 ranges | 3–4 ranges |
|---|---|---|---|---|---|---|
| seed | 8 | 119988 | 2707 | 75 | 9 | 0 |
| bytes | 8 | 119512 | 2719 | 102 | 11 | 0 |
| seed | 12 | 79944 | 1960 | 74 | 9 | 2 |
| bytes | 12 | 78640 | 1531 | 79 | 3 | 1 |

- isInRange has the same rule weight (3) as isIpv4/isIpv6/isLoopback/isMulticast.
- In real policies it gets about 15% of isIpv4's count.
- Multi-range calls are about 10% of isInRange calls. The `IpAddrTypes` prior alone would give
  43% (3/7).

## The rule and schedule are fine

- Rule: `Cedar/Validation/Relational/Typing.lean:2213`, using `IpAddrTypes` (line 830). It matches
  the Lean typechecker (`typeOfIsInRange`), the Lean evaluator (`ExtFun.lean:75`) and the Rust
  validator (variadic, at least one range, `typecheck.rs:2421`).
- Derived schedule (`HasTypeExtCall_2_3`):
  1. `tys ← IpAddrTypes`;
  2. `SizeSplit.draw [HasTypeList.floor tys, HasType.floor ipAddr]`;
  3. ranges (`HasTypeList_2`);
  4. address (`HasType_2_6`).

## Cause (three parts)

### 1. Floors understate the real minimum size

- `HasType_2_6.floor (.ext .ipAddr)` = 0.
- The 0 comes from `getAttrPath`, which has floor 0 for EVERY type, because its premise
  (`ReachExpr`) is outside the mutual block.
- In practice `getAttrPath` only works at size 0 when the schema has a reachable attribute of
  that type, which is rare.
- `HasTypeList.floor` for n ipaddr types is n. The real minimum is about 2n.

Measured success, empty env, 400 draws each (`the local probe output (probe2.out, not included)`):

| target | size 0 | 1 | 2 | 3 | 4 | 8 |
|---|---|---|---|---|---|---|
| `HasType ipAddr` | 0 | 361 | 386 | 393 | 398 | – |
| `HasTypeList [ip]` | – | 0 | 163 | 257 | 279 | 335 |
| `HasTypeList [ip,ip]` | – | 0 | 0 | 0 | 61 | 183 |

### 2. No retry after a failed premise

- `SizeSplit.draw` respects the (too low) floors and often hands a premise size 0 or 1.
- That premise fails, the whole isInRange alternative fails, and backtracking moves to a sibling
  rule that succeeds.
- Drawing `HasTypeExtCall` directly at `.bool .anyBool`, 2000 draws, isInRange vs isIpv4:
  19 vs 261 at size 4, 68 vs 276 at size 8, 95 vs 255 at size 12.
- The other extension functions show about 12% failure.

### 3. The range count ignores the remaining size

- `IpAddrTypes` is drawn at `initSize`, not the local size.
- Its prior is 4/7 one range and 3/7 two or more, whatever budget is left.
- Each extra range needs about 2 more size and is another chance of a starved premise.

Ruled out: weights and favor functions (`favorRequestVars` doesn't mention isInRange), and `id`
forcing.

## Likely broader impact (to confirm)

The same floor-0 understatement applies to every type with no size-0 producer in the env:

- decimal, datetime, duration;
- probably record types and other elimination-reached types.

So the same starvation likely explains other low-frequency constructs.

Open check (agent running 2026-12-18): `==` with record operands and anyBool-`if` with record
branches.

- The handwritten corpus reaches Rust's record least-upper-bound code on accepted inputs
  (`types.rs` 344–377 and 1195–1243). The derived corpus (21.6k inputs) never does.
- The CURRENT schedules are already type-dependent (generate x₁, then `Lub` with t₁ as input, then
  x₂ at t₂), so a generate-then-check schedule is NOT the cause there.
- A first scale model gives many record `==` (532 of 730), so it does not reproduce the problem.

## Relation to earlier floor work (project_floor-tightness, 2026-11-30)

- Already known: Cedar HasType floors are about 0/1. Elimination rules (getAttr/getTag schema
  shortcuts, fst, ite, ==) cap the floor at 1. The schema shortcut is real, so certified floors
  left the main HasType floors unchanged.
- The user DECLINED a schema-table floor (per-schema closure of supplied types) and any
  budgeted/iterative runtime floors. Wanted: static, cheap floors.
- Fix 1 below is close to that declined idea. Raise it with the user explicitly; don't just
  implement it.

## Candidate fixes (none applied)

1. **Env-dependent floor for rules whose premise is outside the block.** `getAttrPath` gets floor
   0 only when the env has a reachable attribute of type `ty`, else no floor. ipaddr would then
   get floor 1 and `[ip]×n` 2n. Close to the declined schema-table floor.
2. **Specimen retries or avoids starvation.** Retry the size split a few times when a premise
   fails, or never hand size 0 to a premise whose type has no size-0 producer in this env. This
   is a runtime change, and the user has avoided runtime floors before.
3. **Draw `IpAddrTypes` at the local size**, or cap the range count at about (size − 1)/2.
   Cedar-side and cheap. On its own, raising the `cons` weight only adds failures.
4. **Stopgap weight:** `.str (.str _ "HasTypeExtCall") "isInRange" => baseWeight * 5 + 1` in
   `favorRequestVars`. Brings isInRange level with isIpv4. Doesn't fix the arity skew.

## Artifacts

- Decoder: `<scratch>/iir_check/src/main.rs` (Rust, links `libCedarFFIGen_all.a`).
- Aggregator: `<scratch>/iir_check/agg.py`.
- Results: `<scratch>/iir_check/out2/*.txt` (earlier run in `out/`).
- Lean probes: `<scratch>/iir_check/lean/{probe,probe2,fl,fl2,pr,list}.lean` with `.out`.
  - Run from `<cedar tree>/cedar-lean` with
    `lake env lean --load-dynlib=…/libsplitmix_SplitMixFFI.so`.
  - `pr.out` = printed schedule, `probe2.out` = success by size, `fl2.out` = HasType floor.
- Coverage evidence:
  - `<scratch>/covcmp_smoke/` (nightly 12 h corpus vs hybrid smoke corpus, same instrumented
    validator).
  - Only-A analysis: `<local job dir>/onlyA.{py,json}`.
- Record ==/if work: `<scratch>/receq/` (`derive_real.out` = current schedules, `base.out` = first
  scale model).

## Addendum 2026-12-18: record `==` / `if` (agent report, <scratch>/receq/)

Result: premise reordering is NOT the fix. The current schedules are already type-dependent.

- `binaryAppEqNonLitLub` (type given): `[x₁,t₁] ← HasType_2_5_6` (type free); `[t₂,lubTy] ← TotalFor.run (Lub t₁)`
  (size-free total worker); `[x₂] ← HasType_2_6 at t₂`; `check ¬BothLit`.
- `iteAnyBool` (type given): `Lub[0,1]` gives t₂, t₃ from lubTy, then x₃@t₃, x₁, CapMerge, x₂@t₂.
  Type free: x₁, CapMerge, x₂ free, Lub(t₂) gives t₃, x₃@t₃.
- My 2026-12-12 "generate-then-check" note is stale for eq. Set/contains still use `LubCompat` as a check (not inspected).

Measurements (real generator, live nodes via typeOf, per 1000 policy-envs; size 8 / 12):
- eqs 458 / 436, eq on records 6 / 5 (all `context == context`), anyBool ifs 4 / 16, record-branch ifs 0 / 0.
- Record-typed live nodes are about 1.4–1.7% of live nodes; policy conditions are tiny (about 9 nodes per policy-env).
- Standalone ExprGen at `bool anyBool` gives non-trivial record eq 7 / 21 / 11 per 1000 exprs at sizes 8 / 12 / 16, so the schedule works when records exist.
- Gap between policy-level and standalone rate is unexplained (tiny conditions, CondBoolType bodies often tt/ff; GuidedPolicy conditions not measured separately).
- Funnel at the eq rule in a record-rich env: x₁ record-typed 27–30%; Lub gives t₂ = t₁ about 75%; x₂ succeeds 70–75%; half of the successes are the identical expression.

Size-split findings (same family as the isInRange starvation above):
- `x₂`'s floor is literally 0: `SizeSplit` only reads floors for variables bound before the first sized step, and t₂ is bound after x₁. So x₂ gets a uniform random share, blind to its type.
- Real minimum sizes of `HasType_2_6` at record types: 1 field 0/150 at size 2 and 150/150 at 4; 3 fields 0/150 at 4 and 150/150 at 8. Derived floor for records is 0 (record rule `some 0`).
- `Lub_1_2.floor` = 0 for every record type; sized Lub[1,2] called directly is `truncated` at small sizes (4 flat fields: 0% at size 8, 52% at 64). Does not affect eq/ite (they use the total worker); latent Specimen floor-derivation bug (SCC calls classified `[base]` but truncated at size 0).
- Fix directions: late split drawing x₂'s share after t₂ is known, or correct floors for the record rule and `getAttrPath`.

Weight-only edit (not applied), `ExprGenWeights.lean` `favorRequestVars`, type-synthesizing modes only (`outputIndices.contains 5`):
- varContext `baseWeight*30+1` (else `*6+1`); `HasType.record` `baseWeight*60+1` (else `*8+1`); `HasTypeRecord.cons` `*12+1` (was `*6+1`).
- Split varContext out of the `varPrincipal | varResource | varContext` arm; new arms before the generic ones.
- Result (non-trivial record eq per 1000 exprs, sizes 8/12/16): control 7/21/11, record×60 only 12/29/30, all three 21/45/32. Throughput unchanged (54 vs 49 expr/s). iteRec stays 0–7 per 1000.
- No spec or proof change; derivations regenerate. Not measured at the policy level or by coverage replay. Small samples (7–45 events).
