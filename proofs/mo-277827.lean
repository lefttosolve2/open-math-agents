import OMAStatements.S_mo_277827

theorem OMA.solution : type_of% @OMA.S_mo_277827.main := fun t c ht => by
  simp only [mul_add, Real.exp_add, MeasureTheory.integral_mul_const, integral_gaussian]
  ring
