import OMAStatements.S_mse_2948192
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2948192.main := by
  have key : ∀ n : ℕ, Nat.centralBinom n ^ 2 * (3 * n + 1) ≤ 16 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hrec := Nat.succ_mul_centralBinom_succ k
      have hpoly : 4 * (2 * k + 1) ^ 2 * (3 * k + 4) ≤ 16 * (k + 1) ^ 2 * (3 * k + 1) := by
        nlinarith [sq_nonneg k]
      have hsq : (k + 1) ^ 2 * Nat.centralBinom (k + 1) ^ 2 = (2 * (2 * k + 1)) ^ 2 * Nat.centralBinom k ^ 2 := by
        rw [show (k + 1) ^ 2 * Nat.centralBinom (k + 1) ^ 2 = ((k + 1) * Nat.centralBinom (k + 1)) ^ 2 by ring, hrec]
        ring
      have h1 : (k + 1) ^ 2 * (Nat.centralBinom (k + 1) ^ 2 * (3 * (k + 1) + 1)) =
          4 * (2 * k + 1) ^ 2 * (3 * k + 4) * Nat.centralBinom k ^ 2 := by
        calc (k + 1) ^ 2 * (Nat.centralBinom (k + 1) ^ 2 * (3 * (k + 1) + 1))
            = ((k + 1) ^ 2 * Nat.centralBinom (k + 1) ^ 2) * (3 * k + 4) := by ring
          _ = _ := by rw [hsq]; ring
      have h2 : (k + 1) ^ 2 * (Nat.centralBinom (k + 1) ^ 2 * (3 * (k + 1) + 1)) ≤ (k + 1) ^ 2 * 16 ^ (k + 1) := by
        rw [h1]
        calc 4 * (2 * k + 1) ^ 2 * (3 * k + 4) * Nat.centralBinom k ^ 2
            ≤ 16 * (k + 1) ^ 2 * (3 * k + 1) * Nat.centralBinom k ^ 2 := Nat.mul_le_mul_right _ hpoly
          _ = 16 * (k + 1) ^ 2 * (Nat.centralBinom k ^ 2 * (3 * k + 1)) := by ring
          _ ≤ 16 * (k + 1) ^ 2 * 16 ^ k := Nat.mul_le_mul_left _ ih
          _ = (k + 1) ^ 2 * 16 ^ (k + 1) := by ring
      exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  intro n hn
  have hR : (Nat.centralBinom n : ℝ) ^ 2 * (3 * n + 1) ≤ 16 ^ n := by exact_mod_cast key n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n : (0 : ℝ) < 2 * n := by linarith
  have hsq : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr h2n
  have hs2 : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * n := Real.sq_sqrt h2n.le
  have hCpos : (0 : ℝ) < Nat.centralBinom n := by exact_mod_cast Nat.centralBinom_pos n
  have h16 : (16 : ℝ) ^ n = ((4 : ℝ) ^ n) ^ 2 := by
    rw [sq, ← mul_pow]; norm_num
  rw [lt_div_iff₀ hsq]
  have hlt : ((Nat.centralBinom n : ℝ) * Real.sqrt (2 * n)) ^ 2 < ((4 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, hs2, ← h16]
    nlinarith [mul_pos hCpos hCpos]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt
