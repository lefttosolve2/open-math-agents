import OMAStatements.S_oeis_a227637

set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227637.main) := by
  intro h
  have h0 := h.2 0
  revert h0
  decide +kernel
