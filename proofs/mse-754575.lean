import OMAStatements.S_mse_754575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_754575.main := by
  intro a b
  constructor
  · intro h
    have h2 : (b - a) * (1 + a * b) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      linarith
    · right
      linarith
  · rintro (rfl | h)
    · ring
    · linear_combination (b - a) * h
