import OMAStatements.S_mse_247987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_247987.main := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have e : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    rw [e]
    nlinarith [ih, hk, Nat.mul_le_mul hk (le_refl (k * k)), Nat.mul_le_mul hk hk, Nat.mul_le_mul_right k hk]
