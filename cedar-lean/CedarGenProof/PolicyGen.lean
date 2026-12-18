import CedarGen.Relational.PolicyGen
import CedarGenProof.ExprGen
import Specimen.Correctness.CompleteOf

/-! # `CedarGen.Relational.PolicyGen`'s derivation, proved sound and complete

The derivation records its soundness steps (`specimen.deferSound`) because the policy generators
draw from the expression generators, whose soundness `CedarGenProof.ExprGen.Sound` proves. -/

open Cedar.Validation.Relational Cedar.Validation.Relational.ExprGen.RequestVars
  Cedar.Validation.Relational.PolicyGen

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option specimen.parallelProofs true
set_option specimen.completeDropUnreachable true
set_option specimen.reachSimpAll false
set_option basalt.walk.pruneDischarge false

#specimen_prove_sound
#specimen_prove_all_but []

#specimen_audit "PolicyGen"
