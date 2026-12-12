import OMAStatements.S_mo_234111
import Mathlib

/-!
# Proof of `mo-234111`
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_234111.main := by
  try unfold OMA.S_mo_234111.row OMA.S_mo_234111.a
  decide +kernel
