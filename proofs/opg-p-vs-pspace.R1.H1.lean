import OMAReductions.R_opg_p_vs_pspace_R1

theorem OMA.solution : OMA.R_opg_p_vs_pspace_R1.H1 := by
  intro h
  obtain ⟨d, V, hV, hL⟩ := h
  refine ⟨_, ?_, hL⟩
  refine ⟨(Polynomial.X : Polynomial ℕ) ^ d + Polynomial.C d, V, hV, ?_⟩
  intro x
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
