import OMAStatements.S_mo_426829
import Mathlib

/-!
# Proof of `mo-426829`
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_426829.main := by
  try unfold OMA.S_mo_426829.fStar
  intros
  try simp only [OMA.S_mo_426829.fStar] at *
  grind
