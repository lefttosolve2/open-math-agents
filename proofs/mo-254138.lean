import OMAStatements.S_mo_254138

theorem OMA.solution : type_of% @OMA.S_mo_254138.main := fun x n => by
  induction n <;> simp_all [Finset.sum_range_succ, mul_add, max_def, abs_eq_max_neg]; split_ifs <;> linarith
