import OMAStatements.S_mo_470850
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_470850.main := by
  try unfold OMA.S_mo_470850.s OMA.S_mo_470850.A
  decide +kernel
