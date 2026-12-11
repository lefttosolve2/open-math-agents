import OMAStatements.S_mo_263127

theorem OMA.solution : type_of% @OMA.S_mo_263127.main := fun t z ht hz => by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 hz) with rfl | rfl <;> simp [ht]
