import OMAStatements.S_mse_1834356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1834356.main := by
  intro a b x
  apply Real.abs_le_sqrt
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 : a ^ 2 + b ^ 2 = (a ^ 2 + b ^ 2) * (Real.sin x ^ 2 + Real.cos x ^ 2) := by rw [h1, mul_one]
  nlinarith [sq_nonneg (a * Real.cos x - b * Real.sin x), h2]
