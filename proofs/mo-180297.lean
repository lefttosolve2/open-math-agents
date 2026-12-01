import OMAStatements.S_mo_180297
import Mathlib

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_180297.main := by
  refine ⟨?_, ?_, ?_⟩ <;> decide
