import OMAStatements.S_mse_2902350
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2902350.main := by
  intro x y hx hy
  rw [ge_iff_le, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hx.le hy.le) (sq_nonneg (x - y)), sq_nonneg (x * y - 1)]
