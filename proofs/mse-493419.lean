import OMAStatements.S_mse_493419
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_493419.main := by
  have key : ∀ m : ℕ, 1 ≤ m → 2 * m ^ m ≤ (m + 1) ^ m := by
    intro m hm
    have hm1 : (0 : ℝ) < m := by exact_mod_cast hm
    have hne : (m : ℝ) ≠ 0 := ne_of_gt hm1
    have b := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / m by
      have : (0 : ℝ) ≤ 1 / m := by positivity
      linarith) m
    rw [mul_one_div_cancel hne] at b
    have e2 : ((m : ℝ) + 1) ^ m = (m : ℝ) ^ m * (1 + 1 / m) ^ m := by
      rw [← mul_pow, mul_add, mul_one, mul_one_div_cancel hne]
    have hp : (0 : ℝ) < (m : ℝ) ^ m := by positivity
    have : (2 : ℝ) * (m : ℝ) ^ m ≤ ((m : ℝ) + 1) ^ m := by
      rw [e2]
      nlinarith [mul_le_mul_of_nonneg_left b hp.le]
    exact_mod_cast this
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have e1 : 2 ^ (k + 1 - 1) = 2 ^ (k - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    show 2 ^ (k + 1 - 1) * Nat.factorial (k + 1) ≤ (k + 1) ^ (k + 1)
    rw [e1, Nat.factorial_succ, pow_succ (k + 1) k]
    calc 2 ^ (k - 1) * 2 * ((k + 1) * Nat.factorial k) = (k + 1) * 2 * (2 ^ (k - 1) * Nat.factorial k) := by ring
      _ ≤ (k + 1) * 2 * k ^ k := Nat.mul_le_mul_left ((k + 1) * 2) ih
      _ = (k + 1) * (2 * k ^ k) := by ring
      _ ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left (k + 1) (key k hk)
      _ = (k + 1) ^ k * (k + 1) := by ring
