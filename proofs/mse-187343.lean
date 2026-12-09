import OMAStatements.S_mse_187343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_187343.main := by
  intro x
  rcases le_or_gt 4 x with h | h
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - 3), abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - 4)]
    constructor <;> intro <;> linarith
  · rcases le_or_gt 3 x with h' | h'
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - 3), abs_of_neg (by linarith : x - 4 < 0)]
      constructor <;> intro <;> linarith
    · rw [abs_of_neg (by linarith : x - 3 < 0), abs_of_neg (by linarith : x - 4 < 0)]
      constructor <;> intro <;> linarith
