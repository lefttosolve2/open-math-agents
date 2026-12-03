import OMAStatements.S_mse_56659
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_56659.main := by
  intro z
  constructor
  · intro h
    have h' : (z - (-1 + Complex.I)) * (z - (-1 - Complex.I)) = 0 := by linear_combination h - Complex.I_sq
    rcases mul_eq_zero.mp h' with h1 | h1
    · left
      linear_combination h1
    · right
      linear_combination h1
  · rintro (rfl | rfl)
    · linear_combination Complex.I_sq
    · linear_combination Complex.I_sq
