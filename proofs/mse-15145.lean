import OMAStatements.S_mse_15145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_15145.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring
