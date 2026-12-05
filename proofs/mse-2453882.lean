import OMAStatements.S_mse_2453882
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2453882.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 4 * k ^ 2 ≤ k ^ 3 := by
      calc 4 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk
        _ = k ^ 3 := by ring
    have h2 : 4 * k ≤ k ^ 2 := by
      calc 4 * k ≤ k * k := Nat.mul_le_mul_right _ hk
        _ = k ^ 2 := by ring
    have h3 : (k + 1) ^ 3 ≤ 3 * k ^ 3 := by nlinarith [h1, h2, hk]
    rw [pow_succ 3 k]
    linarith [h3, ih]
