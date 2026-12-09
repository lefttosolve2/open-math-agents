import OMAStatements.S_mse_3643337
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3643337.main := by
  intro x
  rw [sub_eq_zero, Real.arccos_eq_arcsin (abs_nonneg _)]
  congr 1
  rw [sq_abs, ← Real.sin_sq, Real.sqrt_sq_eq_abs]
