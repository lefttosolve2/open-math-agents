import OMAStatements.S_mo_456701

open OMA.S_mo_456701

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_456701.main := by
  intro l hl m hm
  obtain ⟨hl₁, hl₂⟩ := Finset.mem_Icc.mp hl
  have hm' := Finset.mem_range.mp hm
  interval_cases l <;> interval_cases m <;> decide +kernel
