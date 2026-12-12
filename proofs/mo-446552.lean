import OMAStatements.S_mo_446552

theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨x, hx⟩, by simp⟩, ?_⟩
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have habs : y - x ≤ |x - y| := by
    rw [abs_sub_comm]
    exact le_abs_self (y - x)
  nlinarith [abs_nonneg (x - y)]
