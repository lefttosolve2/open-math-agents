import OMAStatements.S_mo_420327
import Mathlib

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_420327.main := by
  norm_num [OMA.S_mo_420327.geometricQuotient] <;> decide
