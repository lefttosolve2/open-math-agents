import OMAStatements.S_mse_1642178
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1642178.main := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    have h1 : k + 1 < Nat.factorial k := by nlinarith
    nlinarith [Nat.mul_le_mul_left (k + 1) h1]
