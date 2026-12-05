import OMAStatements.S_mse_1856948
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1856948.main := by
  intro x y hx hy
  nlinarith [mul_nonneg (add_pos hx hy).le (sq_nonneg (x - y))]
