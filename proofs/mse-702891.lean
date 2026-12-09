import OMAStatements.S_mse_702891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_702891.main := by
  intro a b c ha hb hc h
  have hp : 0 < a * b * c := mul_pos (mul_pos ha hb) hc
  have hq0 : 0 ≤ a * b + b * c + c * a := by positivity
  have hq : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hq2 : 3 * (a * b * c) * (a + b + c) ≤ (a * b + b * c + c * a) ^ 2 := by
    nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
  have h3 : 3 * (a * b * c) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 3 * (a * b * c) by linarith), mul_self_le_mul_self hq0 hq]
  have h4 := Real.sqrt_le_sqrt h3
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hp.le, Real.sqrt_sq (by positivity)] at h4
  exact h4
