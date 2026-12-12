import OMAStatements.S_mse_1181932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1181932.main := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have e : 4 ^ (k + 1) = 4 ^ k * 4 := pow_succ 4 k
    rw [e]
    nlinarith [ih, hk, Nat.mul_le_mul hk hk]
