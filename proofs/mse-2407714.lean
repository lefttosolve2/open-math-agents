import OMAStatements.S_mse_2407714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2407714.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    linarith
