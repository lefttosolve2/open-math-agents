import OMAReductions.R_OeisA117545_conjecture_R3

theorem OMA.solution : OMA.R_OeisA117545_conjecture_R3.H2 := by
  intro n _ hp
  refine ⟨2, by norm_num, ?_⟩
  rw [Polynomial.cyclotomic_two]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have h : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.natAbs_natCast]
  exact hp
