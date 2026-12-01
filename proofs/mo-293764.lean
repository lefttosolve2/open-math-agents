import OMAStatements.S_mo_293764

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_293764.main := by
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> decide
