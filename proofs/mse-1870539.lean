import OMAStatements.S_mse_1870539
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1870539.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 3 k]
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | h
    · norm_num
    · nlinarith [ih, h, Nat.mul_le_mul h h, Nat.mul_le_mul_right k h]
