import OMAStatements.S_mse_813940
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_813940.main := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ (m + 1)]
    push_cast
    ring
