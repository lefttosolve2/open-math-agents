import OMAStatements.S_mo_333523

open OMA.S_mo_333523

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_333523.main := by
  intro n hn
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> decide +kernel
