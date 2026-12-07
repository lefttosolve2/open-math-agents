import OMAStatements.S_mse_1694180
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1694180.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left (m + 1) (show m ^ 2 + 1 ≤ Nat.factorial m from ih), Nat.mul_le_mul_right (m ^ 2) hm, Nat.mul_le_mul_right m hm]
