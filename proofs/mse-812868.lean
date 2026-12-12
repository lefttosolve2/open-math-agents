import OMAStatements.S_mse_812868
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_812868.main := by
  intro x1 x2 x3 p q hx2 hx3 h1 h2 h3 h4
  have hp : x1 * x2 * x3 = x2 + x3 := by
    rw [h4]
    field_simp
    ring
  have key : x1 * x2 * x3 = -x1 := by linarith
  have hq : x1 = q := by linarith
  rw [← hq, ← h2]
  linear_combination key + x1 ^ 2 * h1
