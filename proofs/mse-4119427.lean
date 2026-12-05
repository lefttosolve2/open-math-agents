import OMAStatements.S_mse_4119427
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4119427.main := by
  intro x y z hx1 hx2 hy1 hy2 hz1 hz2 hs
  have h1 : 0 ≤ (x - 2) * (y - 2) * (z - 2) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h2 : 0 ≤ (7 - x) * (7 - y) * (7 - z) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hz : z = 12 - x - y := by linarith
  subst hz
  nlinarith [h1, h2]
