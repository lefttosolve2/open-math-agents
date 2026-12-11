import OMAStatements.S_mse_3144691
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3144691.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    nlinarith [ih, hk]
