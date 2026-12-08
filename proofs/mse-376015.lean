import OMAStatements.S_mse_376015
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_376015.main := by
  refine Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr one_lt_two) (fun n => ?_)
  set x : ℝ := 1 / (n : ℝ) with hx
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hx1 : x ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hx]
    · rw [hx, div_le_one (by exact_mod_cast hn)]
      exact Nat.one_le_cast.mpr hn
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hc1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have hc2 : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos (x := x)
  have hcp : 0 < Real.cos x := by nlinarith
  have hl1 : Real.log (Real.cos x) ≤ 0 := Real.log_nonpos hcp.le hc1
  have hl2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hcp)
  rw [Real.log_inv] at hl2
  have hq : (Real.cos x)⁻¹ ≤ 1 + x ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hcp]
    nlinarith [mul_le_mul_of_nonneg_left hc2 (by positivity : (0 : ℝ) ≤ 1 + x ^ 2), sq_nonneg x,
      mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx2)]
  have hxx : x ^ 2 = 1 / (n : ℝ) ^ 2 := by rw [hx, div_pow, one_pow]
  rw [Real.norm_eq_abs, abs_of_nonpos hl1]
  linarith
