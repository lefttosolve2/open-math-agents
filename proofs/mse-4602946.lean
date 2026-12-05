import OMAStatements.S_mse_4602946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4602946.main := by
  intro x y hx hy
  nlinarith [mul_nonneg (sq_nonneg (x - y)) (show 0 ≤ 2 * x + y by linarith), mul_nonneg (sq_nonneg (y - 1)) (show 0 ≤ 2 * y + 1 by linarith), mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ x + 2 by linarith)]
