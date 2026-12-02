import OMAStatements.S_mse_514087
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_514087.main := by
  intro x y h
  have h2 : (x - y) * (2 * (x + y) - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · omega
