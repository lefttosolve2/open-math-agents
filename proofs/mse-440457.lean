import OMAStatements.S_mse_440457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_440457.main := by
  intro x hx
  obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by ring⟩
  rw [show 2 * t / 2 = t by ring, Real.tan_eq_sin_div_cos, Real.cos_two_mul, Real.sin_two_mul]
  rw [Real.sin_two_mul] at hx
  have hc : Real.cos t ≠ 0 := fun h0 => hx (by rw [h0]; ring)
  rw [div_eq_div_iff hx hc]
  linear_combination (-2 * Real.cos t) * Real.sin_sq_add_cos_sq t
