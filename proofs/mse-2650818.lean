import OMAStatements.S_mse_2650818
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2650818.main := by
  intro x y hx hy
  have hs : 0 < x + y := by linarith
  have key : (1 + 1 / x) * (1 + 1 / y) - (1 + 2 / (x + y)) ^ 2 = (y - x) ^ 2 * (x + y + 1) / (x * y * (x + y) ^ 2) := by
    field_simp
    ring
  have : 0 ≤ (y - x) ^ 2 * (x + y + 1) / (x * y * (x + y) ^ 2) := by positivity
  linarith
