import OMAStatements.S_mse_1998228
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1998228.main := by
  intro a ha
  have h : a + 1 / a - 2 = (a - 1) ^ 2 / a := by
    field_simp <;> ring
  have h2 : 0 ≤ (a - 1) ^ 2 / a := by positivity
  linarith
