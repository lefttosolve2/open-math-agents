import OMAStatements.S_mo_117562

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : type_of% @OMA.S_mo_117562.main := by
  unfold OMA.S_mo_117562.Adj
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> decide +kernel
