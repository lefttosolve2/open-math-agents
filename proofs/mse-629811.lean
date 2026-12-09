import OMAStatements.S_mse_629811
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_629811.main := by
  intro x y z hx hy hz h
  have t : ∀ u : ℝ, 0 < u → (1 + u) ^ 2 / (2 * u ^ 2 + (1 - u) ^ 2) ≤ 4 * u + 4 / 3 := by
    intro u hu
    have hd : 0 < 2 * u ^ 2 + (1 - u) ^ 2 := by
      have := sq_nonneg (1 - u)
      have := mul_pos hu hu
      nlinarith
    rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg (sq_nonneg (3 * u - 1)) (by linarith : (0 : ℝ) ≤ 4 * u + 1)]
  linarith [t x hx, t y hy, t z hz]
