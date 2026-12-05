import OMAStatements.S_mo_129138

theorem OMA.solution : type_of% @OMA.S_mo_129138.main := by
  constructor
  · intro z hz
    simp only [pow_succ, tsum_mul_right, tsum_geometric_of_norm_lt_one hz, div_eq_mul_inv]
    exact mul_comm _ _
  · intro z w hz hw h
    have nz : (1 : ℂ) - z ≠ 0 := by
      intro h0
      have he := sub_eq_zero.mp h0
      subst z
      simpa using hz
    have nw : (1 : ℂ) - w ≠ 0 := by
      intro h0
      have he := sub_eq_zero.mp h0
      subst w
      simpa using hw
    have hm := (div_eq_div_iff nz nw).mp h
    linear_combination hm
