import OMAStatements.S_mo_456701

open OMA.S_mo_456701

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_456701.main := by
  intro ℓ hℓ m hm
  simp only [Finset.mem_Icc, Finset.mem_range] at hℓ hm
  rcases hℓ with ⟨hℓ_lower, hℓ_upper⟩
  interval_cases ℓ <;> interval_cases m <;> decide +kernel
