import OMAStatements.S_mo_450548

theorem OMA.solution : type_of% @OMA.S_mo_450548.main := by
  intro r _ hr
  refine ⟨Real.exp_zero, Real.hasDerivAt_exp, ?_⟩
  intro t ht
  rw [abs_of_pos (Real.exp_pos t)]
  exact hr.le.trans (Real.one_le_exp ht)
