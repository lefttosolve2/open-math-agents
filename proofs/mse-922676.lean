import OMAStatements.S_mse_922676
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_922676.main := by
  intro a x
  have h := Real.sin_sq_add_cos_sq a
  have h' : (x ^ 2 + 1) * (Real.sin a ^ 2 + Real.cos a ^ 2 - 1) = 0 := by rw [h]; ring
  nlinarith [sq_nonneg ((1 - Real.sin a) * x - Real.cos a), sq_nonneg (Real.cos a * x - (1 + Real.sin a)), h']
