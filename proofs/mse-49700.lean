import OMAStatements.S_mse_49700
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_49700.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    have h0 : 6 ≤ k := hk
    have h1 : (k + 1) ^ 2 ≤ k ^ 3 := by
      have a : 6 * k ^ 2 ≤ k ^ 3 := by
        calc 6 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ h0
          _ = k ^ 3 := by ring
      have b : 6 * k ≤ k ^ 2 := by
        calc 6 * k ≤ k * k := Nat.mul_le_mul_right _ h0
          _ = k ^ 2 := by ring
      nlinarith [a, b, h0]
    calc (k + 1) ^ 3 = (k + 1) * (k + 1) ^ 2 := by ring
      _ ≤ (k + 1) * k ^ 3 := Nat.mul_le_mul_left _ h1
      _ < (k + 1) * Nat.factorial k := Nat.mul_lt_mul_of_pos_left ih (by omega)
