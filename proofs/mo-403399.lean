import OMAStatements.S_mo_403399

-- All three images are computed over the closed interval from 1 through 10.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_403399.main := by
  refine ⟨?_, ?_, ?_⟩ <;> decide
