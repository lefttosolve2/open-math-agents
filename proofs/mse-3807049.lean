import OMAStatements.S_mse_3807049
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3807049.main := by
  intro x y hx hy h
  have hxy : 0 < x - y := by nlinarith [pow_pos hx 3, pow_pos hy 3]
  have hq : (0 : ℝ) < (x - 2 * y) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - 2 * y), mul_pos hy hy]
  have key : (x ^ 2 + 4 * y ^ 2) * (x - y) < 1 * (x - y) := by nlinarith [mul_pos hy hq]
  exact lt_of_mul_lt_mul_right key hxy.le
