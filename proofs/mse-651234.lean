import OMAStatements.S_mse_651234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_651234.main := by
  intro x
  have key : ∀ t : ℝ, 0 ≤ t → (t ^ ((1 : ℝ) / 3)) ^ 3 = t := by
    intro t ht
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
    norm_num
  rcases le_or_gt 0 x with hx | hx
  · exact ⟨_, key x hx⟩
  · refine ⟨-((-x) ^ ((1 : ℝ) / 3)), ?_⟩
    rw [neg_pow, key (-x) (by linarith)]
    norm_num
