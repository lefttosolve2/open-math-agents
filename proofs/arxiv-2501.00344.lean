import OMAStatements.S_arxiv_2501_00344

open OMA.S_arxiv_2501_00344

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00344.main := by
  intro τ _
  have hnu : 0 < nu τ := by
    unfold nu
    apply one_div_pos.mpr
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  constructor
  · unfold profile
    rw [mul_zero, zero_add, ← Real.rpow_mul hnu.le]
    rw [show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one, sub_self]
  intro x hx
  let w (y : ℝ) : ℝ := (3 / 2 : ℝ) * y + (nu τ) ^ (3 / 2 : ℝ)
  have hw : 0 < w x :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hx) (Real.rpow_pos_of_pos hnu _)
  have hw_deriv : HasDerivAt w (3 / 2 : ℝ) x := by
    simpa only [w, mul_one] using
      ((hasDerivAt_id' x).const_mul (3 / 2 : ℝ)).add_const ((nu τ) ^ (3 / 2 : ℝ))
  have hderiv := (hw_deriv.rpow_const (p := (2 / 3 : ℝ)) (Or.inl hw.ne')).sub_const (nu τ)
  have hcoef : (3 / 2 : ℝ) * (2 / 3) = 1 := by norm_num
  have hexponent : (2 / 3 : ℝ) - 1 = -(2 / 3 * (1 / 2)) := by norm_num
  rw [hcoef, one_mul, hexponent, Real.rpow_neg hw.le] at hderiv
  have hsum : nu τ + profile τ x = w x ^ (2 / 3 : ℝ) := by
    change nu τ + (w x ^ (2 / 3 : ℝ) - nu τ) = _
    abel
  rw [hsum, Real.sqrt_eq_rpow, ← Real.rpow_mul hw.le, one_div]
  exact hderiv
