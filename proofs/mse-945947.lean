import OMAStatements.S_mse_945947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_945947.main := by
  intro x hx
  constructor
  · intro h
    by_contra hne
    have := Real.log_lt_sub_one_of_pos hx hne
    linarith
  · intro h
    subst h
    simp
