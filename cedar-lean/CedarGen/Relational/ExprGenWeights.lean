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

import CedarGen.Relational.InstanceLaws
import Specimen.Basalt
import Specimen.Correctness.FloorOf

/-! # Weightings for the expression generators

The weight modifiers `ExprGen` (`RequestVars`) and `ExprGenBalanced` (`Balanced`) derive `HasType`
under, in a module of their own so that the two derivations build in parallel. -/

namespace Cedar.Validation.Relational.ExprGen

open Cedar.Spec
open Cedar.Data
open Cedar.Validation
open Scoring Schedules

def favorStructure (baseWeight : Nat) (ctorName : Lean.Name) (_outputIndices : List Nat)
    (_deriveSort : DeriveSort) (_scoreBadness : Nat) (_isRec : Bool) (_size : Nat)
    (_numBase _numRec : Nat) (_numRecCalls : Nat) : Nat :=
  match ctorName with
  | .str _ "hasTagAnyBool" | .str _ "hasTagTt" | .str _ "hasTagFf" | .str _ "getTag" =>
    baseWeight * 2 + 1
  | .str (.str _ "HasType") "record"     => baseWeight * 8 + 1
  | .str (.str _ "HasTypeRecord") "cons" => baseWeight * 6 + 1
  | .str _ "unaryAppIsEmpty"             => baseWeight * 10 + 1
  | .str _ "binaryAppEqLitSame" | .str _ "binaryAppEqLitDiff" => max 1 (baseWeight / 2)
  | .str _ "getAttrEntityReq" | .str _ "getAttrEntityOpt" | .str _ "getAttrRecordReq"
  | .str _ "getAttrRecordOpt" => baseWeight * 2 + 1
  | .str (.str _ "HasType") "set"        => baseWeight * 3 + 1
  | .str _ "callExt"                     => baseWeight * 2 + 1
  | _                                    => baseWeight

def favorRequestVars (baseWeight : Nat) (ctorName : Lean.Name) (outputIndices : List Nat)
    (_deriveSort : DeriveSort) (_scoreBadness : Nat) (_isRec : Bool) (size : Nat)
    (_numBase _numRec : Nat) (_numRecCalls : Nat) : Nat :=
  match ctorName with
  | .str _ "varPrincipal" | .str _ "varResource" | .str _ "varContext" => baseWeight * 6 + 1
  -- Reads that start from a capability (and a tag read, which always does): a size-0 rule when the
  -- typing of the receiver is a total inference, like the capability rules they replace.
  | .str _ "getAttrRecordOpt" | .str _ "getAttrEntityOpt" | .str _ "getTag" =>
    if size ≤ 1 then baseWeight * 40 + 1 else baseWeight * 2 + 1
  | .str _ "getAttrEntityReq" | .str _ "hasAttrEntity" => baseWeight * 4 + 1
  -- Generating the expression (index 2, after the flags `decl` and `syn`): `getAttrPath`; typing a
  -- given one: `getAttrRecord`. The other one weighs 1, not 0: a rule of weight 0 is never drawn, and
  -- the generator would not be complete for the derivations that use it.
  | .str (.str _ "HasType") "getAttrRecordReq" => if outputIndices.contains 2 then 1 else baseWeight * 3 + 1
  | .str (.str _ "HasType") "getAttrPath" => if outputIndices.contains 2 then baseWeight * 3 + 1 else 1
  | .str _ "hasAttrRecord" => baseWeight * 3 + 1
  -- The capability-granting test: its `¬ CapTagMem` check makes its schedule read as costly, which
  -- cuts its base weight to a third of `hasTagFf`'s, though the check rarely fails.
  | .str _ "hasTagAnyBool" => baseWeight * 10 + 1
  -- A granting `hasTag` with a read of its tag beside it.
  | .str _ "andHasTagUse" => baseWeight * 10 + 1
  | .str _ "iteHasTagUse" => baseWeight * 5 + 1
  -- Where a granting `hasTag` can sit (anyBool left operand), and the `==` whose open-typed left
  -- operand a `getTag` can fill, whatever the tag type.
  | .str _ "andAnyAny" | .str _ "andAnyTt" | .str _ "andAnyFf" => baseWeight * 2 + 1
  | .str _ "binaryAppEqNonLitLub" => baseWeight * 4 + 1
  | .str _ "hasTagTt" | .str _ "hasTagFf" => baseWeight * 2 + 1
  -- Applies only where a usable capability is in scope, so a high weight costs little elsewhere. It
  -- grows with the size left, as the recursive rules it competes with do.
  | .str (.str _ "HasType") "record"     => baseWeight * 8 + 1
  | .str (.str _ "HasTypeRecord") "cons" => baseWeight * 6 + 1
  | .str _ "unaryAppIsEmpty"             => baseWeight * 10 + 1
  | .str _ "binaryAppEqLitSame" | .str _ "binaryAppEqLitDiff" => max 1 (baseWeight / 2)
  | .str (.str _ "HasType") "set"        => baseWeight * 3 + 1
  | .str _ "callExt"                     => baseWeight * 2 + 1
  -- `has` paths: the path rule as often as `has`, and the chain past its first name.
  | .str (.str _ "HasType") "extHasAttr" => baseWeight * 4 + 1
  | .str (.str _ "HasPathStart") "fromRequestVar" => baseWeight * 6 + 1
  | .str (.str _ "HasPathStart") "fromEntityType" => baseWeight * 3 + 1
  | .str (.str _ "HasPathNames") "throughAttr" => baseWeight * 4 + 1
  | .str (.str _ "HasPathNames") "lastUndeclared" | .str (.str _ "HasPathNames") "firstUndeclared" =>
    max 1 (baseWeight / 4)
  | _                                    => baseWeight

-- The modifiers' equation lemmas, made here once, into this module: `specimen.precomputeWeights`
-- unfolds a modifier for each rule it weighs, and each derivation task would make them again (7 s
-- each) where first needed. (`#check` would make them and drop them.)
run_cmd Lean.Elab.Command.liftTermElabM do
  discard <| Lean.Meta.getEqnsFor? ``favorStructure
  discard <| Lean.Meta.getEqnsFor? ``favorRequestVars

end Cedar.Validation.Relational.ExprGen
