import OMAStatements.S_mse_1387753
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1387753.main := by
  intro α h
  obtain ⟨t, rfl⟩ : ∃ t, α = 2 * t := ⟨α / 2, by ring⟩
  rw [show 2 * t / 2 = t by ring]
  rw [Real.sin_two_mul, Real.cos_two_mul] at h ⊢
  have hc : Real.cos t ≠ 0 := by
    intro h0
    apply h
    linear_combination (2 * (Real.sin t + Real.cos t)) * h0
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff h hc]
  linear_combination (-2 * Real.cos t) * Real.sin_sq_add_cos_sq t
