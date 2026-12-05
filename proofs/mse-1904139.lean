import OMAStatements.S_mse_1904139
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1904139.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have e1 : 5 ^ (k + 1 + 1) = 5 ^ (k + 1) * 5 := pow_succ _ _
    have e2 : 6 ^ (2 * (k + 1) - 1) = 6 ^ (2 * k - 1) * 36 := by
      rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]
      norm_num
    rw [e1, e2]
    omega
