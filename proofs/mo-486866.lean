import OMAStatements.S_mo_486866
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_486866.main := by
  try unfold OMA.S_mo_486866.UnaryIsomorphic OMA.S_mo_486866.UnaryProduct
  decide +kernel
