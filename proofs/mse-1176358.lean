import OMAStatements.S_mse_1176358
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1176358.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show k + 1 - 1 = k - 1 + 1 by omega, Finset.sum_Icc_succ_top (show 1 ≤ k - 1 + 1 by omega), ih,
      Nat.sub_add_cancel (show 1 ≤ k by omega)]
    push_cast
    ring
