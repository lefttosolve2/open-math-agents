import OMAStatements.S_mse_661467
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_661467.main := by
  intro x y X Y
  rw [← Real.sqrt_mul (by positivity)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x * Y - y * X)]))
