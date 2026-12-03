import OMAStatements.S_mse_365457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_365457.main := by
  intro x n hn
  rw [abs_pow]
  exact Real.pow_rpow_inv_natCast (abs_nonneg x) hn
