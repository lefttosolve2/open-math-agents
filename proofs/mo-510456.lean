import OMAStatements.S_mo_510456
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_510456.main := by
  try unfold OMA.S_mo_510456.FirstAt
  decide +kernel
