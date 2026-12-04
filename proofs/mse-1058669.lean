import OMAStatements.S_mse_1058669
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1058669.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith [Nat.factorial_pos k, Nat.mul_le_mul_right k.factorial hk]
