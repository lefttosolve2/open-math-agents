import OMAStatements.S_mse_1491733
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1491733.main := by
  intro x y h1 h2
  have h3 : (x + y) ^ 3 = 1000 := by linear_combination h1 + 3 * h2
  have h4 : (x + y - 10) * ((x + y) ^ 2 + 10 * (x + y) + 100) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 h4 with h | h
  · linarith
  · exfalso
    nlinarith [sq_nonneg (x + y + 5)]
