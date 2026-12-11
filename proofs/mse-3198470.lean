import OMAStatements.S_mse_3198470
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3198470.main := by
  intro a b c ha hb hc h
  have hq : 0 < a * b + b * c + c * a := by positivity
  have h1 : 8 * ((a + b + c) * (a * b + b * c + c * a)) ≤ 9 := by
    nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]
  have h2 : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h3 : 64 * (3 * (a * b + b * c + c * a)) * (a * b + b * c + c * a) ^ 2 ≤ 81 := by
    have hs0 : 0 ≤ 8 * ((a + b + c) * (a * b + b * c + c * a)) := by positivity
    have h4 := mul_self_le_mul_self hs0 h1
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (a * b + b * c + c * a))]
  have h5 : (a * b + b * c + c * a) ^ 3 ≤ (3 / 4 : ℝ) ^ 3 := by nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h5
