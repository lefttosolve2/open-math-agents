import OMAStatements.S_mse_175554
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_175554.main := by
  intro A hs hc
  rw [Real.cos_two_mul, Real.sin_two_mul]
  first
    | (field_simp; ring)
    | field_simp
