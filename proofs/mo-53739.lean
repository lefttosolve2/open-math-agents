import OMAStatements.S_mo_53739

theorem OMA.solution : type_of% @OMA.S_mo_53739.main := by
  intro c hc
  constructor
  · intro x hx
    have hne : x + c ≠ 0 := (add_pos_of_nonneg_of_pos hx hc).ne'
    have hAffine : HasDerivAt (fun y : ℝ => y + c) 1 x :=
      (hasDerivAt_id' (x := x)).add_const c
    constructor
    · simpa only [div_eq_mul_inv, neg_mul, one_mul] using hAffine.fun_inv hne
    · have hSquare : HasDerivAt (fun y : ℝ => (y + c) ^ 2) (2 * (x + c)) x := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using hAffine.fun_pow 2
      have hValue : -(-(2 * (x + c)) / ((x + c) ^ 2) ^ 2) = 2 * ((x + c)⁻¹) ^ 3 := by
        field_simp [hne]
      simpa only [hValue] using (hSquare.fun_inv (pow_ne_zero 2 hne)).fun_neg
  · norm_num
