import OMAStatements.S_mo_245556

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_245556.main := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
