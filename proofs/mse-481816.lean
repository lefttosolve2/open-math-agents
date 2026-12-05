import OMAStatements.S_mse_481816
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_481816.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton]
    norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h2 : (k + 1) ^ 4 = k ^ 4 + (k + 1) ^ 3 + (3 * k ^ 3 + 3 * k ^ 2 + k) := by ring
    have h3 : 0 ≤ 3 * k ^ 3 + 3 * k ^ 2 + k := Nat.zero_le _
    rw [h2]
    linarith
