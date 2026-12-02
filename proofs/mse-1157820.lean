import OMAStatements.S_mse_1157820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1157820.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (k + 1)]
    linarith
