import OMAStatements.S_mse_4119841
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4119841.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have e : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [e, pow_succ 3 (k - 2)]
    have h20 : 20 ≤ k := hk
    have h4 : 20 * k ^ 4 ≤ k ^ 5 := by
      have := Nat.mul_le_mul_right (k ^ 4) h20
      rw [show k ^ 5 = k * k ^ 4 by ring]
      exact this
    have h3 : 20 * k ^ 3 ≤ k ^ 4 := by
      have := Nat.mul_le_mul_right (k ^ 3) h20
      rw [show k ^ 4 = k * k ^ 3 by ring]
      exact this
    have h2 : 20 * k ^ 2 ≤ k ^ 3 := by
      have := Nat.mul_le_mul_right (k ^ 2) h20
      rw [show k ^ 3 = k * k ^ 2 by ring]
      exact this
    have h1 : 20 * k ≤ k ^ 2 := by
      have := Nat.mul_le_mul_right k h20
      rw [show k ^ 2 = k * k by ring]
      exact this
    have key : (k + 1) ^ 5 ≤ 3 * k ^ 5 := by nlinarith
    linarith
