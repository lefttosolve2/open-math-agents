import OMAStatements.S_mo_424040

open OMA.S_mo_424040

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_424040.main := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  obtain ⟨hn_lo, hn_hi⟩ := hn
  interval_cases n <;> decide
