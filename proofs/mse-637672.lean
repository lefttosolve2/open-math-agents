import OMAStatements.S_mse_637672
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_637672.main := by
  intro x hs hc
  have h1 : 1 - Real.cos x ^ 2 = Real.sin x ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq x]
  rw [h1, Real.tan_eq_sin_div_cos]
  field_simp
