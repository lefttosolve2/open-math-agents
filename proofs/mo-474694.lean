import OMAStatements.S_mo_474694

theorem OMA.solution : type_of% @OMA.S_mo_474694.main := by
  intro K _ h2 m A h1 hsq
  have d1 : A.det * A.det = 1 := by
    have := congrArg Matrix.det h1
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have d2 : A.det * A.det = (-1) ^ m := by
    have := congrArg Matrix.det hsq
    rwa [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one] at this
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at d2
  have e : (1 : K) = -1 := d1.symm.trans d2
  apply h2
  rw [← one_add_one_eq_two]
  nth_rewrite 1 [e]
  exact neg_add_cancel 1
