import OMAStatements.S_mse_2555645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2555645.main := by
  intro x hs hc
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq x]
