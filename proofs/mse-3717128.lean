import OMAStatements.S_mse_3717128
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3717128.main := by
  intro x y z hx hy hz h
  have key : ∀ t : ℝ, 0 < t → (3 * t + 1) / (t + 1) ≤ 9 / 8 * t + 9 / 8 := by
    intro t ht
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (3 * t - 1)]
  linarith [key x hx, key y hy, key z hz]
