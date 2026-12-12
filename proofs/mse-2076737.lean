import OMAStatements.S_mse_2076737
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2076737.main := by
  refine ⟨1, ?_⟩
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h : 4 + 2 * Real.sqrt 3 = (1 + Real.sqrt 3) ^ 2 := by linear_combination -h3
  rw [h, Real.sqrt_sq (by positivity)]
  push_cast
  ring
