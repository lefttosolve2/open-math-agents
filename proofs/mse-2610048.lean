import OMAStatements.S_mse_2610048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2610048.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast [Nat.factorial_succ]
    ring
