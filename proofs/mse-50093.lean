import OMAStatements.S_mse_50093
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_50093.main := by
  intro A hA
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, A = 2 * θ := ⟨A / 2, by ring⟩
  rw [show 2 * θ / 2 = θ by ring, Real.tan_eq_sin_div_cos]
  rw [Real.sin_two_mul, Real.cos_two_mul] at hA ⊢
  have hden : 1 + 2 * Real.sin θ * Real.cos θ + (2 * Real.cos θ ^ 2 - 1) =
      2 * Real.cos θ * (Real.sin θ + Real.cos θ) := by ring
  rw [hden] at hA ⊢
  have hc : Real.cos θ ≠ 0 := fun h => hA (by rw [h]; ring)
  rw [div_eq_div_iff hA hc]
  linear_combination (-2 * Real.cos θ) * Real.sin_sq_add_cos_sq θ
