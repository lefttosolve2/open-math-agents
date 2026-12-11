import OMAStatements.S_mse_2646467
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2646467.main := by
  intro x y z hx hy hz hs
  have t : ∀ u : ℝ, 1 ≤ u → (37 - 12 * u) / 169 ≤ 1 / (3 * u ^ 2 + 1) := by
    intro u hu
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (u - 2)) (by linarith : (0 : ℝ) ≤ 36 * u + 33)]
  have t1 := t x hx
  have t2 := t y hy
  have t3 := t z hz
  linarith
