import OMAStatements.S_mse_726442
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_726442.main := by
  intro θ hs hc
  rw [div_add_div _ _ hc hs, div_eq_div_iff (mul_ne_zero hc hs) hs]
  have h := Real.sin_sq_add_cos_sq θ
  linear_combination Real.sin θ * h
