import OMAStatements.S_mse_2643121
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2643121.main := by
  intro x y z hx hy hz h1 h2 h3
  have key : 3 * (x * y + y * z + z * x) ^ 2 = 2 * ((x ^ 2 + x * y + y ^ 2) * (y ^ 2 + y * z + z ^ 2) + (y ^ 2 + y * z + z ^ 2) * (x ^ 2 + x * z + z ^ 2) + (x ^ 2 + x * z + z ^ 2) * (x ^ 2 + x * y + y ^ 2)) - ((x ^ 2 + x * y + y ^ 2) ^ 2 + (y ^ 2 + y * z + z ^ 2) ^ 2 + (x ^ 2 + x * z + z ^ 2) ^ 2) := by
    ring
  rw [h1, h2, h3] at key
  have hpos : 0 < x * y + y * z + z * x := by positivity
  have h : (x * y + y * z + z * x - 2) * (x * y + y * z + z * x + 2) = 0 := by
    linear_combination (1 / 3 : ℝ) * key
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith
