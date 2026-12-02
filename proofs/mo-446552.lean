import OMAStatements.S_mo_446552

theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨x, hx⟩, by simp⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have habs : (y : ℝ) - x ≤ |x - (y : ℝ)| := by linarith [neg_le_abs (x - (y : ℝ))]
  have hnn : 0 ≤ |x - (y : ℝ)| := abs_nonneg _
  nlinarith
