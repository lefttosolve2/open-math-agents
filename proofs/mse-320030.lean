import OMAStatements.S_mse_320030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_320030.main := by
  intro x y z h
  have h' : (x - y) * (y - z) * (z - x) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · left
      linarith
    · right
      left
      linarith
  · right
    right
    linarith
