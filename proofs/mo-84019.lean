import OMAStatements.S_mo_84019

theorem OMA.solution : type_of% @OMA.S_mo_84019.main := fun x hx y => ⟨by
    rintro rfl
    have hs := Real.sq_sqrt (show 0 ≤ x ^ 2 - 1 by nlinarith)
    have := Real.sqrt_nonneg (x ^ 2 - 1)
    exact ⟨Real.log_nonneg (by linarith), by
      rw [Real.cosh_log (by linarith), inv_eq_of_mul_eq_one_right (b := x - √(x ^ 2 - 1)) (by linear_combination -hs)]; ring⟩,
  fun ⟨hy, h⟩ => by rw [← h, Real.cosh_sq', add_sub_cancel_left, Real.sqrt_sq (Real.sinh_nonneg_iff.2 hy), Real.cosh_add_sinh, Real.log_exp]⟩
