import OMAStatements.S_mo_372469

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_372469.main := by
  intro E _ _ v hv
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hself : ⟪v, v⟫_ℝ = ‖v‖ * ‖v‖ := real_inner_self_eq_norm_mul_norm v
  refine ⟨?_, ?_⟩
  · rw [hself, div_self (mul_ne_zero hnorm hnorm), Real.arccos_one]
  · rw [inner_neg_right, norm_neg, hself, neg_div, div_self (mul_ne_zero hnorm hnorm), Real.arccos_neg_one]
