import OMAStatements.S_mse_3349261
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3349261.main := by
  intro x hx hx1
  have hne : x⁻¹ ≠ 1 := by
    intro h1
    have h2 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
    rw [h1, mul_one] at h2
    linarith
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr hx) hne
  rw [Real.log_inv] at h
  rw [one_div]
  linarith
