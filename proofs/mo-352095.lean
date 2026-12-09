import OMAStatements.S_mo_352095

open OMA.S_mo_352095

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_352095.main := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  obtain ⟨hn_lower, hn_upper⟩ := hn
  interval_cases n <;> decide
