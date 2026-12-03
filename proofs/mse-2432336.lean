import OMAStatements.S_mse_2432336
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2432336.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have a1 : n ^ 3 * 8 ≤ n ^ 3 * n := Nat.mul_le_mul_left _ hn
    have a2 : n ^ 2 * 8 ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
    have a3 : n * 8 ≤ n * n := Nat.mul_le_mul_left _ hn
    have h4 : (n + 1) ^ 4 ≤ 3 * n ^ 4 := by nlinarith [a1, a2, a3, hn]
    rw [pow_succ (3 : ℕ) n]
    nlinarith [ih, h4]
