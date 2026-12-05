import OMAStatements.S_mse_1336026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1336026.main := by
  intro x y z hx hy hz h
  have hD : 0 < y + z + 2 * y * z := by positivity
  have hx' : x * (y + z + 2 * y * z) = 1 - y * z := by linarith
  have key : 0 ≤ 4 * (1 - y * z) + (y + z - 2) * (y + z + 2 * y * z) := by
    rcases le_total (y + z) 4 with hs | hs
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - (y + z)) (sq_nonneg (y - z)),
        mul_nonneg (by linarith : (0 : ℝ) ≤ y + z + 2) (sq_nonneg (y + z - 2))]
    · nlinarith [mul_pos hy hz, sq_nonneg (y + z - 1)]
  nlinarith [mul_pos hx hD]
