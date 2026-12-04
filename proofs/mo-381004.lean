import OMAStatements.S_mo_381004
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_381004.main := by
  try unfold OMA.S_mo_381004.ksubsets OMA.S_mo_381004.diff OMA.S_mo_381004.wsep OMA.S_mo_381004.cyclicInterval OMA.S_mo_381004.admissible OMA.S_mo_381004.orderedCount
  decide +kernel
