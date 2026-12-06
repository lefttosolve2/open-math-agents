import OMAStatements.S_mse_1772201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1772201.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ, pow_succ 3]
    nlinarith [ih, Nat.zero_le (3 ^ k)]
