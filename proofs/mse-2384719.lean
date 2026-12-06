import OMAStatements.S_mse_2384719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2384719.main := by
  intro θ h
  obtain ⟨t, rfl⟩ : ∃ t, θ = 2 * t := ⟨θ / 2, by ring⟩
  rw [Real.sin_two_mul, Real.cos_two_mul] at h
  rw [show 2 * t / 2 = t by ring, Real.sin_two_mul, Real.cos_two_mul]
  have hden : 1 + 2 * Real.sin t * Real.cos t + (2 * Real.cos t ^ 2 - 1) = 2 * Real.cos t * (Real.sin t + Real.cos t) := by ring
  rw [hden] at h
  have hc : Real.cos t ≠ 0 := fun hc => h (by rw [hc]; ring)
  have hsc : Real.sin t + Real.cos t ≠ 0 := fun hs => h (by rw [hs]; ring)
  rw [Real.tan_eq_sin_div_cos, hden, div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hc) hsc) hc]
  have := Real.sin_sq_add_cos_sq t
  linear_combination (-2 * Real.cos t) * this
