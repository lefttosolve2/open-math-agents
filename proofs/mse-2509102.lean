import OMAStatements.S_mse_2509102
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2509102.main := by
  intro x y hx hy
  have e : (2 * x + 3 * y) * (8 / x + 3 / y) - 49 = 6 * (x - 2 * y) ^ 2 / (x * y) := by
    field_simp
    ring
  have h : 0 ≤ 6 * (x - 2 * y) ^ 2 / (x * y) := by positivity
  linarith
