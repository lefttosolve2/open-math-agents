import OMAStatements.S_mse_1600101
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1600101.main := by
  have hc := Real.cos_pi_div_five
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hs : Real.sin (Real.pi / 5) ^ 2 = 1 - Real.cos (Real.pi / 5) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 5)]
  have h72 : Real.cos (2 * Real.pi / 5) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]
  have hin : 4 * Real.sin (Real.pi / 5) ^ 2 - 1 = ((Real.sqrt 5 - 1) / 2) ^ 2 := by
    rw [hs, hc]
    linear_combination (-1 / 2 : ℝ) * h5
  have h1 : (1 : ℝ) ≤ Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpos : 0 ≤ (Real.sqrt 5 - 1) / 2 := by linarith
  rw [hin, Real.sqrt_sq hpos, h72, hc]
  linear_combination (-1 / 8 : ℝ) * h5
