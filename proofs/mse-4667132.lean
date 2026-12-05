import OMAStatements.S_mse_4667132
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4667132.main := by
  intro x hx
  have hA : 0 < (3 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
  have hB : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
  have h4 : (4 : ℝ) ≤ 2 ^ x := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hx
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at this
    exact this
  have h9 : 9 * (2 : ℝ) ^ x ≤ 4 * 3 ^ x := by
    have := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 2 / 3 by norm_num) (by norm_num) hx
    rw [show ((2 : ℝ) / 3) ^ (2 : ℝ) = 4 / 9 by norm_num, Real.div_rpow (by norm_num) (by norm_num)] at this
    rw [div_le_iff₀ hA] at this
    linarith
  have e : (1.5 : ℝ) ^ x = 3 ^ x / 2 ^ x := by
    rw [show (1.5 : ℝ) = 3 / 2 by norm_num, Real.div_rpow (by norm_num) (by norm_num)]
  rw [e, gt_iff_lt, div_lt_iff₀ hB]
  nlinarith [mul_le_mul_of_nonneg_right h9 (show (0 : ℝ) ≤ 2 ^ x - 1 by linarith)]
