import OMAStatements.S_mo_352095

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_352095.main := by
  intro n hn
  have h : n = 2 ∨ n = 3 ∨ n = 4 := by
    rw [Finset.mem_Icc] at hn; omega
  rcases h with rfl | rfl | rfl <;> decide +kernel
