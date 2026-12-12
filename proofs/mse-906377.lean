import OMAStatements.S_mse_906377
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_906377.main := by
  refine ⟨24, -7, 25, fun x => ?_⟩
  rw [Real.cos_two_mul, Real.sin_two_mul]
  push_cast
  linear_combination Real.sin_sq_add_cos_sq x
