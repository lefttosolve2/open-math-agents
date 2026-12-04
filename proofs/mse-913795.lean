import OMAStatements.S_mse_913795
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_913795.main := by
  intro α x y h0 h1 hx hy
  have := Real.geom_mean_le_arith_mean2_weighted h0.le (by linarith : (0:ℝ) ≤ 1 - α) hx hy (by ring)
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - α) hx, mul_nonneg h0.le hy]
