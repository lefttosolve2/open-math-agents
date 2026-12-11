import OMAStatements.S_mse_2324685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2324685.main := by
  intro x
  rw [show 6 * x = 2 * (3 * x) by ring, Real.cos_two_mul, Real.cos_three_mul]
  ring
