import OMAStatements.S_mse_688869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_688869.main := by
  intro x y
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]
