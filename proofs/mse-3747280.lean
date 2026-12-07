import OMAStatements.S_mse_3747280
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3747280.main := by
  intro x hc hc2
  obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by ring⟩
  have ht : 2 * t / 2 = t := by ring
  rw [ht] at hc2 ⊢
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_two_mul]
  rw [Real.cos_two_mul] at hc ⊢
  have hDX : (2 * Real.cos t ^ 2 - 1) * (2 * Real.cos t ^ 2 - 1)⁻¹ = 1 := mul_inv_cancel₀ hc
  have hCY : Real.cos t * (Real.cos t)⁻¹ = 1 := mul_inv_cancel₀ hc2
  linear_combination (-(Real.sin t * (Real.cos t)⁻¹)) * hDX + (2 * Real.sin t * Real.cos t * (2 * Real.cos t ^ 2 - 1)⁻¹) * hCY
