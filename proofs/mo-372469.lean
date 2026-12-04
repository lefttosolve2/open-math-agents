import OMAStatements.S_mo_372469

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_372469.main := by
  intro E _ _ v hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  constructor
  · rw [real_inner_self_eq_norm_sq, sq, div_self (mul_ne_zero hn hn), Real.arccos_one]
  · rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg, sq, neg_div,
      div_self (mul_ne_zero hn hn), Real.arccos_neg_one]
