import OMAStatements.S_mse_1449320
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1449320.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h3 : 17 * k ^ 3 ≤ k ^ 4 := by
      calc 17 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right _ hk
        _ = k ^ 4 := by ring
    have h2 : 17 * k ^ 2 ≤ k ^ 3 := by
      calc 17 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk
        _ = k ^ 3 := by ring
    have h1 : 17 * k ≤ k ^ 2 := by
      calc 17 * k ≤ k * k := Nat.mul_le_mul_right _ hk
        _ = k ^ 2 := by ring
    have key : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by nlinarith [h1, h2, h3, hk]
    rw [pow_succ 2 k]
    linarith [key, ih]
