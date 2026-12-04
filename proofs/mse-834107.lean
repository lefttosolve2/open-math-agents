import OMAStatements.S_mse_834107
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_834107.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h16 : 4 * 4 ≤ k * k := Nat.mul_le_mul hk hk
    have e : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
    rw [e]
    nlinarith [ih, h16]
