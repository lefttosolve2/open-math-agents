import OMAStatements.S_mse_980196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_980196.main := by
  intro a b ha hb h
  have h1 : (a + 1) * (b + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact ha (by linarith)
  · exact hb (by linarith)
