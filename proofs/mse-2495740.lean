import OMAStatements.S_mse_2495740
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2495740.main := by
  have h := (Real.continuous_cos.tendsto 0).inv₀ (by simp)
  simpa [one_div] using h
