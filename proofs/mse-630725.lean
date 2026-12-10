import OMAStatements.S_mse_630725
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_630725.main := by
  intro A hc
  have h1 := Real.sin_sq_add_cos_sq A
  have hs : 1 - Real.sin A ≠ 0 := by
    intro h
    have h2 : Real.sin A = 1 := by linarith
    rw [h2] at h1
    have h3 : Real.cos A ^ 2 = 0 := by nlinarith
    exact hc (by simpa using h3)
  rw [Real.tan_eq_sin_div_cos]
  have e : 1 / Real.cos A - Real.sin A / Real.cos A = (1 - Real.sin A) / Real.cos A := by ring
  rw [e]
  field_simp
  nlinarith [h1]
