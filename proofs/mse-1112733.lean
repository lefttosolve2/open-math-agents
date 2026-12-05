import OMAStatements.S_mse_1112733
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1112733.main := by
  intro a ha
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ a = t ^ 2 := ⟨Real.sqrt a, Real.sqrt_nonneg _, (Real.sq_sqrt ha).symm⟩
  rw [Real.sqrt_sq ht]
  nlinarith [mul_nonneg (sq_nonneg (t - 1)) (show (0 : ℝ) ≤ t ^ 4 + 2 * t ^ 3 + 2 * t ^ 2 + 2 * t + 2 by positivity)]
