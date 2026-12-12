import OMAStatements.S_mse_1312145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1312145.main := by
  intro θ
  rw [Real.cos_arcsin, ← Real.sqrt_sq_eq_abs]
  congr 1
  linarith [Real.sin_sq_add_cos_sq θ]
