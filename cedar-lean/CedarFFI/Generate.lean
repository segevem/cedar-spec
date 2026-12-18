/-
 Copyright Cedar Contributors

 Licensed under the Apache License, Version 2.0 (the "License");
 you may not use this file except in compliance with the License.
 You may obtain a copy of the License at

      https://www.apache.org/licenses/LICENSE-2.0

 Unless required by applicable law or agreed to in writing, software
 distributed under the License is distributed on an "AS IS" BASIS,
 WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 See the License for the specific language governing permissions and
 limitations under the License.
-/

import Basalt.Fuzz.Basic
import Basalt.IO
import CedarGen.Relational.PolicyGen
import CedarGen.Relational.SchemaGenFDerive
import CedarProto.Encode
import Lean.Data.Json

/-! # Inputs from the derived generators, for the Rust harness

`generateSchemaPolicies` draws a schema with the derived `GenTypeEnvF` generator, every flag on (a
well-formed schema whose names Rust accepts, `genTypeEnvF_iff_validateWellFormed`), then policies
with the derived `ValidGuidedPolicy` generator over the schema's request environments (each valid
for the schema, `validate_generated`). Both run at `IO`, on Basalt's SplitMix.

Parameters, as JSON: `seed`, `size` (the generators' size, default 8), `budget` (the most request
environments a schema has, default 8), `count` (policies, default 8). The result is

  `[u32 schema length][Schema][u32 n]`, then `n` times `[u32 length][PolicySet of one policy]`

with lengths little-endian, or empty bytes when no schema was found. -/

-- Compiling the calls to the derived instances takes the compiler longer than the default allows.
set_option maxHeartbeats 0

namespace CedarFFI.Generate

open Cedar.Spec Cedar.Validation Cedar.Validation.Relational
open Cedar.Validation.Relational.SchemaGen Cedar.Validation.Relational.PolicyGen

/-- The generators' monad at `IO`: failure, and running out of fuel, are both `none`. -/
abbrev G := ExceptT Specimen.Exhaustion (OptionT IO)

/-- SplitMix64's finalizer: consecutive seeds give unrelated streams. -/
def scramble (seed : UInt64) : UInt64 :=
  let x := seed + 0x9e3779b97f4a7c15
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

/-- Run `g` from `seed`. -/
def run (seed : UInt64) (g : G α) : IO (Option α) := do
  ioGen.set (SplitMix.ofSeed (scramble seed))
  match ← g.run.run with
  | some (.ok a) => pure (some a)
  | _ => pure none

/-- Whether `ty` mentions the entity type `ety`. -/
partial def mentions (ety : EntityType) : CedarType → Bool
  | .entity e => e == ety
  | .set ty => mentions ety ty
  | .record rty => rty.toList.any fun (_, qty) => mentions ety qty.getType
  | _ => false

/-- Rust's `try_validate` (cedar#2745) rejects a schema where an entity type or action of a
namespace `NS` that has actions of its own mentions the actions of the empty namespace in an
attribute, tag or context type: printed and parsed again, `Action` there would mean `NS::Action`.
The schema generator does not know this rule, so `schema` skips such schemas. -/
def actionRefsUnambiguous (ets : EntitySchema) (acts : ActionSchema) : Bool :=
  let actTys := acts.toList.map (·.1.ty)
  match actTys.find? (·.path.isEmpty) with
  | none => true
  | some root =>
    let shadowed (owner : EntityType) :=
      !owner.path.isEmpty && actTys.contains { root with path := owner.path }
    let refers (tys : List CedarType) := tys.any (mentions root)
    ets.toList.all (fun (ety, e) => !shadowed ety || match e with
      | .standard s => !refers (s.attrs.toList.map (·.2.getType) ++ s.tags.toList)
      | .enum _ => true) &&
    acts.toList.all fun (uid, a) => !shadowed uid.ty || !refers (a.context.toList.map (·.2.getType))

/-- A schema, from the first of `attempts` seeds the generator succeeds on whose schema Rust
accepts (`actionRefsUnambiguous`). -/
def schema (seed : UInt64) (size budget : Nat) (attempts : Nat := 16) : IO (Option TypeEnv) := do
  for i in [0:attempts] do
    if let some (_, env) ← run (seed * 64 + i.toUInt64) (BacktrackGenFor.gen
        (P := fun p : HierMode × TypeEnv => GenTypeEnvF true true true true true true p.1 budget p.2)
        (G := G) size size) then
      if actionRefsUnambiguous env.ets env.acts then
        return some env
  return none

/-- `count` policies valid for `S`, from consecutive seeds, skipping the seeds the generator fails
on (at most `count * 64` seeds in all). -/
def policies (S : Schema) (seed : UInt64) (size count : Nat) : IO (List Policy) := do
  let mut out := #[]
  for i in [0:count * 64] do
    if out.size ≥ count then break
    if let some p ← run (seed + i.toUInt64) (BacktrackGenFor.gen
        (P := fun p => ValidGuidedPolicy S.ets S.acts S.environments p) (G := G) size size) then
      out := out.push p
  return out.toList

private def u32 (n : Nat) : ByteArray :=
  ⟨#[n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]⟩

private def framed (b : ByteArray) : ByteArray := u32 b.size ++ b

private def param (j : Lean.Json) (key : String) (default : Nat) : Nat :=
  (j.getObjValAs? Nat key).toOption.getD default

@[export generateSchemaPolicies]
unsafe def generateSchemaPoliciesFFI (req : ByteArray) : ByteArray :=
  unsafeIO (do
    let j := (Lean.Json.parse (String.fromUTF8! req)).toOption.getD (.mkObj [])
    let seed := (param j "seed" 0).toUInt64
    let size := param j "size" 8
    match ← schema seed size (param j "budget" 8) with
    | none => return .empty
    | some env =>
      let ps ← policies env.schema (scramble seed) size (param j "count" 8)
      return ps.foldl (fun acc p => acc ++ framed (CedarProto.Encode.encodePolicies [p]))
        (framed (CedarProto.Encode.encodeSchema env) ++ u32 ps.length))
  |>.toOption.getD .empty

/-! ## Driven by a fuzzer's bytes

`generateSchemaPoliciesFromBytes` runs the same generators at Basalt's `FuzzGen`, whose draws read
the input's bytes, so that a coverage-guided fuzzer's mutations of the input change the generators'
choices ("parametric fuzzing"). One buffer is read through: the schema's draws, then each policy's.
Past its end every draw reads zeros. The input is `[u32 size][u32 budget][u32 count]` then the bytes,
little-endian; the result is `generateSchemaPolicies`'. -/

/-- The generators' monad at `FuzzGen`. -/
abbrev GF := ExceptT Specimen.Exhaustion (OptionT Basalt.Fuzz.FuzzGen)

/-- Run `g` from state `s`: its value, if it found one, and the state after its draws. -/
def runF (g : GF α) (s : Basalt.Fuzz.FuzzState) : Option α × Basalt.Fuzz.FuzzState :=
  match g.run.run.run s with
  | some (some (.ok a), s') => (some a, s')
  | some (_, s') => (none, s')
  | none => (none, s)

/-- A schema and up to `count` policies valid for it from `bytes` (at most `count * 4` policy
attempts, the later ones reading on where the earlier ones stopped). -/
def fromBytes (bytes : ByteArray) (size budget count : Nat) : Option (TypeEnv × List Policy) := Id.run do
  let s0 : Basalt.Fuzz.FuzzState := { buffer := bytes, cursor := 0 }
  let (some (_, env), s) := runF (BacktrackGenFor.gen
      (P := fun p : HierMode × TypeEnv => GenTypeEnvF true true true true true true p.1 budget p.2)
      (G := GF) size size) s0
    | return none
  if !actionRefsUnambiguous env.ets env.acts then return none
  let S := env.schema
  let mut s := s
  let mut out := #[]
  for _ in [0:count * 4] do
    if out.size ≥ count then break
    let (p?, s') := runF (BacktrackGenFor.gen
      (P := fun p => ValidGuidedPolicy S.ets S.acts S.environments p) (G := GF) size size) s
    s := s'
    if let some p := p? then out := out.push p
  return some (env, out.toList)

private def readU32 (b : ByteArray) (i : Nat) : Nat :=
  (b.get! i).toNat ||| ((b.get! (i+1)).toNat <<< 8) ||| ((b.get! (i+2)).toNat <<< 16) |||
    ((b.get! (i+3)).toNat <<< 24)

@[export generateSchemaPoliciesFromBytes]
def generateSchemaPoliciesFromBytesFFI (req : ByteArray) : ByteArray :=
  if req.size < 12 then .empty else
  match fromBytes (req.extract 12 req.size) (readU32 req 0) (readU32 req 4) (readU32 req 8) with
  | none => .empty
  | some (env, ps) =>
    ps.foldl (fun acc p => acc ++ framed (CedarProto.Encode.encodePolicies [p]))
      (framed (CedarProto.Encode.encodeSchema env) ++ u32 ps.length)


/-! ## Rewinding and recording the fuzzer's draws

Two variants of the fuzzer-driven run, for comparing how guidance fares when a failed branch's bytes
are not left in the input. Both run the generators at `GT`, whose backtracking (`searchT`) can
* `rewind`: restore the cursor when a branch fails, so that the next branch reads the bytes the
  failed one did (the choice's bytes read again over the branches left);
* `record`: log each draw's range and value, and when a branch succeeds after failed ones, replace
  the draws of this search by one draw of the successful branch's slot among all the branches,
  followed by that branch's own draws. The log then holds only the choices that lead to the result,
  and encoding it (`encodeLog`) gives an input that reproduces the same run (`normalizeFromBytes`). -/

structure TState where
  fs : Basalt.Fuzz.FuzzState
  /-- The draws so far, as (range, value - lo), when recording. -/
  log : Array (Nat × Nat) := #[]
  rewind : Bool := false
  record : Bool := false
  /-- Past the input's end, read a fixed pseudo-random stream (byte `i` a function of `i` alone)
  rather than zeros, so that a short input still makes full-size choices. -/
  extend : Bool := false

abbrev TG := StateT TState Option

instance : Inhabited (TG α) := ⟨fun _ => none⟩

/-- Byte `i` of the stream past an input's end: SplitMix64's finalizer of `i`, low byte. -/
def tailByte (i : Nat) : UInt8 := (scramble i.toUInt64).toUInt8

/-- `Basalt.Fuzz.readNat`, past the end reading `tailByte` when extending. -/
def readNatT (s : TState) (n : Nat) : Nat × Basalt.Fuzz.FuzzState := Id.run do
  let mut acc := 0
  let mut c := s.fs.cursor
  for _ in [0:n] do
    let b := if c < s.fs.buffer.size then s.fs.buffer.get! c else if s.extend then tailByte c else 0
    acc := acc * 256 + b.toNat
    c := c + 1
  return (acc, { s.fs with cursor := c })

/-- The log, taken out of the state (which keeps an empty one). Not inlined: written inline, the
compiler keeps the state alive while the log is pushed to, so the log is shared and every `push`
copies it (recording was quadratic in the number of draws). -/
@[noinline] def TState.takeLog (s : TState) : Array (Nat × Nat) × TState := (s.log, { s with log := #[] })

instance : RandomChoice TG where
  choose lo hi h := do
    let range := hi - lo + 1
    let n := Basalt.Fuzz.bytesFor range
    -- The state is taken apart and rebuilt inside `modifyGet`, so that the log is not shared and
    -- `push` is in place.
    let v ← modifyGet fun s =>
      let (raw, fs') := readNatT s n
      let v := raw % range
      let record := s.record && range > 1
      let (log, s) := s.takeLog
      (v, { s with fs := fs', log := if record then log.push (range, v) else log })
    if hv : v < range then
      pure (ULift.up ⟨lo + v, by omega⟩)
    else
      pure (ULift.up ⟨lo, by omega⟩)

/-- The generators' monad at `TG`. -/
abbrev GT := ExceptT Specimen.Exhaustion (OptionT TG)

open Specimen.Backtrack in
/-- Specimen's `searchWith` over branches annotated with their slot's start among all `total`
weights, rewinding and recording as `TState` asks; `top` is the log's size when the search began. -/
def searchT (total top : Nat) : Nat → List (Nat × (Nat × (Unit → GT α))) → Option Specimen.Exhaustion →
    OptionT TG (Except Specimen.Exhaustion α)
  | _, [], acc => finish acc
  | 0, _, acc => finish acc
  | fuel + 1, gs@(_ :: _), acc => OptionT.mk do
    -- Only the cursor is kept for rewinding: holding the whole state would share the log.
    let fs0 := (← get).fs
    let n ← RandomChoice.choose 0 (sumWeights gs - 1) (Nat.zero_le _)
    match pickDrop gs n.down.val with
    | none => (finish acc).run
    | some (_, (start, g), rest) =>
      -- `mark` is needed before the branch runs: compiled as a plain `let`, it is computed after the
      -- branch, from a log kept alive across it, which shares the log and makes every `push` in
      -- the branch copy it (recording was quadratic in the number of draws). The test is never true
      -- (`top` is the log's size when the search began); it forces the size now.
      let mark := (← get).log.size
      if mark < top then (finish acc).run else
      match ← (g ()).run.run with
      | some (.ok a) =>
        -- The draws between `top` and `mark` (this search's first choice and the failed branches'
        -- draws) are replaced by one draw of the slot. In place and in constant time: the slot
        -- overwrites the first choice's entry, and a skip entry (range 0, value = how many entries
        -- follow it to skip, see `encodeLog`) covers the rest. Copying the log here made recording
        -- quadratic in the number of draws.
        modify fun s =>
          if s.record then
            if total > 1 && mark > top then
              let (log, s) := s.takeLog
              let log := log.set! top (total, start)
              let log := if mark > top + 1 then log.set! (top + 1) (0, mark - top - 2) else log
              { s with log := log }
            else if total ≤ 1 then s  -- one branch: nothing was drawn for the choice, nothing failed
            else
              { s with log := (s.log.extract 0 top |>.push (total, start)) ++ s.log.extract mark s.log.size }
          else s
        pure (some (.ok a))
      | other =>
        if (← get).rewind then modify fun s => { s with fs := fs0 }
        match other with
        | some (.error e) => (searchT total top fuel rest (some (acc.elim e (max · e)))).run
        | _ => (searchT total top fuel rest acc).run

/-- Each branch with its slot's start among the weights. -/
def annotate (gs : List (Nat × (Unit → GT α))) : List (Nat × (Nat × (Unit → GT α))) :=
  (gs.foldl (fun (acc, k) (w, g) => (acc.push (w, (k, g)), k + w)) (#[], 0)).1.toList

instance (priority := high) instBacktrackGT : Specimen.Backtrack GT where
  backtrack gs := ExceptT.mk (OptionT.mk do
    let top := (← get).log.size
    (searchT (Specimen.Backtrack.sumWeights gs) top gs.length (annotate gs) none).run)

-- `MonoBacktrack` is a proposition the derived workers' signatures ask of their monad; it is
-- erased, and the workers are already defined. Not proved for `searchT` yet (experiment only).
instance : Specimen.MonoBacktrack GT := sorry

/-- Run `g` from `s`. -/
def runT (g : GT α) (s : TState) : Option α × TState :=
  match g.run.run.run s with
  | some (some (.ok a), s') => (some a, s')
  | some (_, s') => (none, s')
  | none => (none, s)

/-- `fromBytes` at `GT`; a failed policy attempt's draws are dropped from the log. -/
def fromBytesT (bytes : ByteArray) (size budget count : Nat) (rewind record extend : Bool) :
    Option (TypeEnv × List Policy) × TState := Id.run do
  let s0 : TState := { fs := { buffer := bytes, cursor := 0 }, rewind, record, extend }
  let (some (_, env), s) := runT (BacktrackGenFor.gen
      (P := fun p : HierMode × TypeEnv => GenTypeEnvF true true true true true true p.1 budget p.2)
      (G := GT) size size) s0
    | return (none, s0)
  if !actionRefsUnambiguous env.ets env.acts then return (none, s0)
  let S := env.schema
  let mut s := s
  let mut out := #[]
  for _ in [0:count * 4] do
    if out.size ≥ count then break
    let logSize := s.log.size
    let (p?, s') := runT (BacktrackGenFor.gen
      (P := fun p => ValidGuidedPolicy S.ets S.acts S.environments p) (G := GT) size size) s
    s := if p?.isSome then s' else { s' with log := s'.log.extract 0 logSize }
    if let some p := p? then out := out.push p
  return (some (env, out.toList), s)

/-- The bytes `FuzzGen`'s `choose` decodes back to the logged draws. -/
def encodeLog (log : Array (Nat × Nat)) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut i := 0
  while i < log.size do
    let (range, v) := log[i]!
    if range == 0 then
      -- a skip entry (see `searchT`): the `v` entries after it are failed branches' draws
      i := i + v + 1
      continue
    let n := Basalt.Fuzz.bytesFor range
    for k in [0:n] do
      out := out.push (v >>> (8 * (n - 1 - k))).toUInt8
    i := i + 1
  return out

private def encodeGenerated : TypeEnv × List Policy → ByteArray
  | (env, ps) => ps.foldl (fun acc p => acc ++ framed (CedarProto.Encode.encodePolicies [p]))
      (framed (CedarProto.Encode.encodeSchema env) ++ u32 ps.length)

/-- `generateSchemaPoliciesFromBytes` at `GT`. The header has a fourth word of flags: bit 0
rewinds failed branches, bit 1 extends the input past its end (`TState.extend`). -/
@[export generateSchemaPoliciesFromBytesT]
def generateSchemaPoliciesFromBytesTFFI (req : ByteArray) : ByteArray :=
  if req.size < 16 then .empty else
  let flags := readU32 req 12
  match (fromBytesT (req.extract 16 req.size) (readU32 req 0) (readU32 req 4) (readU32 req 8)
      (flags &&& 1 != 0) false (flags &&& 2 != 0)).1 with
  | none => .empty
  | some r => encodeGenerated r

/-- The input's canonical form: the draws that lead to its result, encoded, so that running it
(without rewinding or extending) gives the same schema and policies. Same header; bit 1 of the
flags reads the extension past the input's end, whose draws the canonical form then spells out. -/
@[export normalizeFromBytes]
def normalizeFromBytesFFI (req : ByteArray) : ByteArray :=
  if req.size < 16 then .empty else
  let flags := readU32 req 12
  match fromBytesT (req.extract 16 req.size) (readU32 req 0) (readU32 req 4) (readU32 req 8)
      false true (flags &&& 2 != 0) with
  | (none, _) => req.extract 16 req.size
  | (some _, s) => encodeLog s.log

end CedarFFI.Generate
