import OMAStatements.S_mse_1709445
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1709445.main := by
  intro x y hx hy
  rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hx hy, mul_pos (mul_pos hx hy) (add_pos hx hy)]
