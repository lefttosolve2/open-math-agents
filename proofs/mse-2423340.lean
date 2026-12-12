import OMAStatements.S_mse_2423340
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2423340.main := by
  intro n
  induction n with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (m + 1) 8]
    ring
