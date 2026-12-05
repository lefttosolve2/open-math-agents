import OMAStatements.S_mse_3097988
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3097988.main := by
  intro x h
  have h1 : x * (x - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h1 with h0 | h2
  · exact Or.inl h0
  · exact Or.inr (by linarith)
