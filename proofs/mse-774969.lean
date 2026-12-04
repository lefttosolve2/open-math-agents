import OMAStatements.S_mse_774969
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_774969.main := by
  constructor
  · intro A B a _
    exact a
  · intro A B h
    by_contra hn
    exact hn (h (fun a => absurd a hn))
