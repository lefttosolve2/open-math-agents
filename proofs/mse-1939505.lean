import OMAStatements.S_mse_1939505
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1939505.main := by
  intro m n
  induction n with
  | zero =>
    rw [Nat.choose_eq_zero_of_lt (by omega : m + 0 + 1 < m + 2)]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show m + (n + 1) = m + n + 1 by ring]
    have p1 : (m + n + 1 + 1).choose (m + 1) = (m + n + 1).choose m + (m + n + 1).choose (m + 1) :=
      Nat.choose_succ_succ (m + n + 1) m
    have p2 : (m + n + 1 + 1).choose (m + 2) = (m + n + 1).choose (m + 1) + (m + n + 1).choose (m + 2) :=
      Nat.choose_succ_succ (m + n + 1) (m + 1)
    rw [p1, p2]
    push_cast
    ring
