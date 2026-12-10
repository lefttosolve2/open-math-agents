import OMAStatements.S_mse_3494866
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3494866.main := by
  intro x
  have h1 := Real.sin_sq_add_cos_sq x
  nlinarith [mul_nonneg (sq_nonneg (Real.sin x)) (sub_nonneg.2 (Real.sin_le_one x)),
             mul_nonneg (sq_nonneg (Real.cos x)) (sub_nonneg.2 (Real.cos_le_one x))]
