import OMAStatements.S_mo_513971
import Mathlib

/-!
# Proof of `mo-513971`
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_513971.main := by
  try unfold OMA.S_mo_513971.lexLe OMA.S_mo_513971.rowSort OMA.S_mo_513971.colSort OMA.S_mo_513971.iter OMA.S_mo_513971.Stable OMA.S_mo_513971.toRows
  decide +kernel
