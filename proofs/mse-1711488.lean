import OMAStatements.S_mse_1711488
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1711488.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h := Nat.mul_mod (6 ^ k) 6 10
    rw [pow_succ]
    omega
