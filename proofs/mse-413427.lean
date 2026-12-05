import OMAStatements.S_mse_413427
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_413427.main := by
  intro n A B hA
  refine ⟨A, hA, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]
