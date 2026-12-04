import OMAStatements.S_mo_107726
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_107726.main := by
  try unfold OMA.S_mo_107726.L OMA.S_mo_107726.S OMA.S_mo_107726.J
  decide +kernel
