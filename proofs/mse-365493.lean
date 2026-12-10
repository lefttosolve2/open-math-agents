import OMAStatements.S_mse_365493
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_365493.main := by
  intro α R
  constructor
  · intro h a hn
    exact hn (h a)
  · intro h a
    by_contra hn
    exact h a hn
