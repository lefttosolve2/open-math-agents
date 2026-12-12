import OMAStatements.S_mse_2705478
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2705478.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.factorial_succ, show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
    nlinarith [Nat.mul_le_mul_right (Nat.factorial m) (show 2 ≤ m + 1 by omega)]
