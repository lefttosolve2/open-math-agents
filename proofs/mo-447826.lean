import OMAStatements.S_mo_447826
import Mathlib

/-!
# Proof of MathOverflow 447826
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_447826.main := by
  unfold OMA.S_mo_447826.alpha OMA.S_mo_447826.beta OMA.S_mo_447826.gamma OMA.S_mo_447826.delta
  decide +kernel
