import OMAStatements.S_mse_2104575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2104575.main := by
  intro θ h
  have h1 := Real.sin_sq_add_cos_sq θ
  have hsq : (Real.sin θ + Real.cos θ) ^ 2 = 1 / 4 := by rw [h]; norm_num
  have hsc : Real.sin θ * Real.cos θ = -3 / 8 := by nlinarith
  have hs : Real.sin θ ≠ 0 := by
    intro h0
    rw [h0] at hsc
    norm_num at hsc
  have hc : Real.cos θ ≠ 0 := by
    intro h0
    rw [h0] at hsc
    norm_num at hsc
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  nlinarith [hsc, h1]
