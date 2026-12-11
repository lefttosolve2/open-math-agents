import OMAStatements.S_mse_432567
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_432567.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    nlinarith
