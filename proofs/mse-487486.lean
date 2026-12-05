import OMAStatements.S_mse_487486
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_487486.main := by
  intro a b ha hb hab
  have key : ∀ t : ℝ, 0 < t → 25 / 4 - 15 * (t - 1 / 2) ≤ (t + 1 / t) ^ 2 := by
    intro t ht
    have e : (t + 1 / t) ^ 2 - (25 / 4 - 15 * (t - 1 / 2)) = (t - 1 / 2) ^ 2 * (t ^ 2 + 16 * t + 4) / t ^ 2 := by
      field_simp
      ring
    have h0 : 0 ≤ (t - 1 / 2) ^ 2 * (t ^ 2 + 16 * t + 4) / t ^ 2 := by positivity
    linarith
  have h1 := key a ha
  have h2 := key b hb
  linarith
