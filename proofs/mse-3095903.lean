import OMAStatements.S_mse_3095903
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3095903.main := by
  intro x hc hs
  have h1 : 1 - Real.cos x ≠ 0 := by
    intro h
    have hc1 : Real.cos x = 1 := by linarith
    have h2 := Real.sin_sq_add_cos_sq x
    rw [hc1] at h2
    have h3 : Real.sin x ^ 2 = 0 := by nlinarith [h2]
    exact hs ((pow_eq_zero_iff two_ne_zero).mp h3)
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq x]
