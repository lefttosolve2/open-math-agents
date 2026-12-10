import OMAStatements.S_mse_583163
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_583163.main := by
  intro x hs
  have h1 := Real.sin_sq_add_cos_sq x
  have hc : 1 - Real.cos x ≠ 0 := by
    intro h
    have h2 : Real.cos x = 1 := by linarith
    rw [h2] at h1
    have h3 : Real.sin x ^ 2 = 0 := by nlinarith
    exact hs (by simpa using h3)
  field_simp
  nlinarith [h1]
