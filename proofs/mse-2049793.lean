import OMAStatements.S_mse_2049793
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2049793.main := by
  intro x
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, x = 2 * t := ⟨x / 2, by ring⟩
  have e1 : 3 * (2 * t) / 2 = 2 * t + t := by ring
  have e2 : 2 * t / 2 = t := by ring
  rw [e1, e2, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination 2 * Real.cos t * Real.sin_sq_add_cos_sq t
