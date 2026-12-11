import OMAStatements.S_mse_2706724
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2706724.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact (Nat.choose_succ_succ' (n + 2) n).symm
