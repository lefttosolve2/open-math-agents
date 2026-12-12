import OMAStatements.S_mse_639890
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_639890.main := by
  intro A B C
  simp only [Real.cos_sub]
  nlinarith [sq_nonneg (Real.cos A + Real.cos B + Real.cos C), sq_nonneg (Real.sin A + Real.sin B + Real.sin C), Real.sin_sq_add_cos_sq A, Real.sin_sq_add_cos_sq B, Real.sin_sq_add_cos_sq C]
