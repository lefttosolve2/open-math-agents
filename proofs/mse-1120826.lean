import OMAStatements.S_mse_1120826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1120826.main := by
  intro n hn
  have key : 2 ^ (3 ^ n) % 9 = 8 := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ, pow_mul, Nat.pow_mod, ih] <;> norm_num
  omega
