import OMAStatements.S_mse_738024
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_738024.main := by
  intro x y z
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h := abs_sub_le x y z
  have ha := Real.sq_sqrt (abs_nonneg (x - y))
  have hb := Real.sq_sqrt (abs_nonneg (y - z))
  nlinarith [mul_nonneg (Real.sqrt_nonneg |x - y|) (Real.sqrt_nonneg |y - z|)]
