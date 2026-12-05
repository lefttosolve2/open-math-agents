import OMAStatements.S_mse_619240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_619240.main := by
  have aux : ∀ m : ℕ, 4 ≤ m → m ^ 4 ≤ 4 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have a1 : 4 * m ^ 3 ≤ m ^ 4 := by
        calc 4 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right _ hm
          _ = m ^ 4 := by ring
      have a2 : 4 * m ^ 2 ≤ m ^ 3 := by
        calc 4 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hm
          _ = m ^ 3 := by ring
      have a3 : 4 * m ≤ m ^ 2 := by
        calc 4 * m ≤ m * m := Nat.mul_le_mul_right _ hm
          _ = m ^ 2 := by ring
      have h1 : (m + 1) ^ 4 ≤ 4 * m ^ 4 := by nlinarith [a1, a2, a3, hm]
      calc (m + 1) ^ 4 ≤ 4 * m ^ 4 := h1
        _ ≤ 4 * 4 ^ m := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (m + 1) := by ring
  have main : ∀ n : ℕ, 3 ≤ n → (n.factorial) ^ 4 ≤ 2 ^ (n ^ 2 + n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => first | norm_num [Nat.factorial] | decide
    | succ n hn ih =>
      have h4 := aux (n + 1) (by omega)
      rw [Nat.factorial_succ, mul_pow]
      have e : 2 ^ ((n + 1) ^ 2 + (n + 1)) = 4 ^ (n + 1) * 2 ^ (n ^ 2 + n) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
        congr 1
        ring
      rw [e]
      exact Nat.mul_le_mul h4 ih
  intro n hn
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h
  · first | norm_num [Nat.factorial] | decide
  · first | norm_num [Nat.factorial] | decide
  · exact main n h
