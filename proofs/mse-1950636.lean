import OMAStatements.S_mse_1950636
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1950636.main := by
  intro x y z hx hy hz
  nlinarith [mul_nonneg (add_pos hx hy).le (sq_nonneg (x - y)), mul_nonneg (add_pos hx hy).le (sq_nonneg (y - z)),
    mul_nonneg (add_pos hx hy).le (sq_nonneg (x - z)), mul_nonneg (add_pos hy hz).le (sq_nonneg (x - y)),
    mul_nonneg (add_pos hy hz).le (sq_nonneg (y - z)), mul_nonneg (add_pos hy hz).le (sq_nonneg (x - z)),
    mul_nonneg (add_pos hx hz).le (sq_nonneg (x - y)), mul_nonneg (add_pos hx hz).le (sq_nonneg (y - z)),
    mul_nonneg (add_pos hx hz).le (sq_nonneg (x - z))]
