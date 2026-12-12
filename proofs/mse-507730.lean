import OMAStatements.S_mse_507730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_507730.main := by
  intro x y z hx hy hz h
  have t : ∀ s : ℝ, 0 < s → 27 - 54 * s ≤ 1 / s ^ 2 := by
    intro s hs
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (3 * s - 1)) (by linarith : (0:ℝ) ≤ 6 * s + 1)]
  linarith [t x hx, t y hy, t z hz]
