import OMAStatements.S_mse_1510416
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1510416.main := by
  intro a b ha hb hab
  have key : ∀ t : ℝ, 0 < t → 55 / 4 - 15 * t ≤ (t + 1 / t) ^ 2 := by
    intro t ht
    rw [← sub_nonneg]
    have e : (t + 1 / t) ^ 2 - (55 / 4 - 15 * t) = (t - 1 / 2) ^ 2 * (t ^ 2 + 16 * t + 4) / t ^ 2 := by
      field_simp
      ring
    rw [e]
    positivity
  linarith [key a ha, key b hb]
