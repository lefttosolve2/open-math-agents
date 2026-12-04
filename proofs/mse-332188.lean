import OMAStatements.S_mse_332188
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_332188.main := by
  intro x y z h h1 h2 h3
  have e2 : y / (y * z + y + 1) = x * y / (x * y + x + 1) := by
    rw [div_eq_div_iff h2 h1]
    linear_combination (-y) * h
  have e3 : z / (z * x + z + 1) = 1 / (x * y + x + 1) := by
    rw [div_eq_div_iff h3 h1]
    linear_combination h
  rw [e2, e3, ← add_div, ← add_div, div_eq_one_iff_eq h1]
  ring
