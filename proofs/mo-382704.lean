import OMAStatements.S_mo_382704

theorem OMA.solution : type_of% @OMA.S_mo_382704.main := by
  refine ⟨Polynomial.eval_X, ?_, ?_, Module.finrank_self ℂ⟩
  · rw [Polynomial.eval_X]
    exact one_ne_zero
  · ext x
    simp
