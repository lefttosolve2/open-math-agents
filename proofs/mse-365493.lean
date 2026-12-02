import OMAStatements.S_mse_365493
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_365493.main := by
  intro A R
  constructor
  · intro h a ha
    exact ha (h a)
  · intro h a
    by_contra ha
    exact h a ha
