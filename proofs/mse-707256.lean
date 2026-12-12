import OMAStatements.S_mse_707256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_707256.main := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : Nat.choose (n + 1 + 1) 3 = Nat.choose (n + 1) 2 + Nat.choose (n + 1) 3 :=
      Nat.choose_succ_succ' (n + 1) 2
    omega
