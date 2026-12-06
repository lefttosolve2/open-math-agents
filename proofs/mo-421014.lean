import OMAStatements.S_mo_421014

theorem OMA.solution : type_of% @OMA.S_mo_421014.main := by
  intro n
  rw [riemannZeta_neg_two_mul_nat_add_one n, mul_zero]
