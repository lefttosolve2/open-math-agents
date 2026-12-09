import OMAStatements.S_mse_510016
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_510016.main := by
  intro x hx
  have hc : 1 - Real.cos x ≠ 0 := by
    intro h0
    have h1 : Real.cos x = 1 := by linarith
    have h2 := Real.sin_sq_add_cos_sq x
    rw [h1] at h2
    exact hx ((pow_eq_zero_iff two_ne_zero).mp (by linarith))
  rw [div_eq_div_iff hc hx]
  linear_combination Real.sin_sq_add_cos_sq x
