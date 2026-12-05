import OMAStatements.S_mse_176500
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_176500.main := by
  intro x hc hcx
  have hs2 : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have hc2 : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    congr 1
    ring
  have hp := Real.sin_sq_add_cos_sq (x / 2)
  have hd : 2 * Real.cos (x / 2) ^ 2 - 1 ≠ 0 := by
    rw [← hc2]
    exact hcx
  have hcs : Real.cos (x / 2) + Real.sin (x / 2) ≠ 0 := by
    intro h
    apply hd
    have h0 : (Real.cos (x / 2) + Real.sin (x / 2)) * (Real.cos (x / 2) - Real.sin (x / 2)) = 0 := by
      rw [h, zero_mul]
    linear_combination h0 + hp
  rw [Real.tan_eq_sin_div_cos, hs2, hc2]
  have e1 : 1 - Real.sin (x / 2) / Real.cos (x / 2) = (Real.cos (x / 2) - Real.sin (x / 2)) / Real.cos (x / 2) := by
    rw [sub_div, div_self hc]
  have e2 : 1 + Real.sin (x / 2) / Real.cos (x / 2) = (Real.cos (x / 2) + Real.sin (x / 2)) / Real.cos (x / 2) := by
    rw [add_div, div_self hc]
  rw [e1, e2, div_div_div_cancel_right₀ hc, div_eq_div_iff hcs hd]
  linear_combination (2 * Real.cos (x / 2)) * hp
