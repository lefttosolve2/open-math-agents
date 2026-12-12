import OMAReductions.R_oeis_a077510_R2

/-! The tangent to log at 4 suffices for the error term in Chebyshev's bound. -/

theorem OMA.solution : OMA.R_oeis_a077510_R2.H1 := by
  intro k hk
  have h : (17 : ℝ) ≤ k := by exact_mod_cast hk
  rw [← div_div]
  refine le_trans (div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by linarith))) (Chebyshev.pi_ge k)
  have ht := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1) / (2 * 2) by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (by norm_num)] at ht
  nlinarith [Real.log_two_gt_d9]
