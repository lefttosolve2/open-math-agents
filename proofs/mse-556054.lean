import OMAStatements.S_mse_556054
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_556054.main := by
  intro a b
  rw [div_le_iff₀ (by positivity), ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (a + b)]
