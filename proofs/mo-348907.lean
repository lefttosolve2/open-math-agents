import OMAStatements.S_mo_348907

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_348907.main := by
  constructor
  · intro n hn k hk
    rw [Finset.mem_Icc] at hn
    rcases hn with ⟨hn2, hn5⟩
    interval_cases n <;> simp only [Finset.mem_range] at hk <;> interval_cases k <;> decide +kernel
  · intro n hn k hk
    rw [Finset.mem_Icc] at hn
    rcases hn with ⟨hn2, hn5⟩
    interval_cases n <;> simp only [Finset.mem_range] at hk <;> interval_cases k <;> decide +kernel
