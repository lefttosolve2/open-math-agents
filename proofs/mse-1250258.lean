import OMAStatements.S_mse_1250258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1250258.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h3 : 3 ≤ m + 1 := by omega
    have hmul : 3 * Nat.factorial m ≤ (m + 1) * Nat.factorial m := Nat.mul_le_mul_right (Nat.factorial m) h3
    nlinarith
