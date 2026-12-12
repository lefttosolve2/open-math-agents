import OMAStatements.S_mse_1521466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1521466.main := by
  intro a ha
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.pi / 4 - a / 2 := ⟨_, rfl⟩
  have ha' : a = Real.pi / 2 - 2 * θ := by rw [hθ]; ring
  rw [← hθ]
  have hsa : Real.sin a = Real.cos (2 * θ) := by rw [ha', Real.sin_pi_div_two_sub]
  have hca : Real.cos a = Real.sin (2 * θ) := by rw [ha', Real.cos_pi_div_two_sub]
  rw [hca, Real.sin_two_mul] at ha
  have hs : Real.sin θ ≠ 0 := fun h => ha (by rw [h]; ring)
  have hc : Real.cos θ ≠ 0 := fun h => ha (by rw [h]; ring)
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsa, hca, Real.sin_two_mul, Real.cos_two_mul]
  have key : 1 / (2 * Real.sin θ * Real.cos θ) - (2 * Real.cos θ ^ 2 - 1) / (2 * Real.sin θ * Real.cos θ) =
      Real.sin θ / Real.cos θ := by
    rw [div_sub_div_same, div_eq_div_iff ha hc]
    linear_combination (-2 * Real.cos θ) * Real.sin_sq_add_cos_sq θ
  exact key.symm
