import OMAStatements.S_mse_1172721
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1172721.main := by
  intro n m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show n + (m + 1) + 1 = (n + m + 1) + 1 by ring,
      Nat.choose_succ_succ (n + m + 1) n, show n + (m + 1) = n + m + 1 by ring, add_comm]
