import OMAStatements.S_mo_53739

theorem OMA.solution : type_of% @OMA.S_mo_53739.main := by
  intro c hc
  refine ⟨fun x hx => ?_, by norm_num⟩
  have hn : x + c ≠ 0 := (add_pos_of_nonneg_of_pos hx hc).ne'
  have h := (hasDerivAt_id' x).add_const c
  constructor
  · have d := h.inv hn
    simp only [div_eq_mul_inv, neg_mul, one_mul] at d
    exact d
  · have d := ((h.pow 2).inv (pow_ne_zero 2 hn)).neg
    have e : 2 * ((x+c)⁻¹)^3 =
        -(-((2 : ℝ) * (x+c)^(2-1 : ℕ) * 1) / ((x+c)^2)^2) := by
      field_simp
      <;> ring
    rw [e]
    norm_num only [Nat.cast_ofNat] at d
    exact d
