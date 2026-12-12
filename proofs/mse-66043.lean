import OMAStatements.S_mse_66043
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_66043.main := by
  intro a ha k hk
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨m, rfl⟩ := ha
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self m
    show (2 : ℤ) ^ 3 ∣ (2 * m + 1) ^ 2 - 1
    exact ⟨t, by linear_combination 4 * ht⟩
  | succ k hk ih =>
    have h2 : (2 : ℤ) ∣ a ^ (2 ^ (k - 2)) + 1 := by
      have h1 : (2 : ℤ) ∣ a ^ (2 ^ (k - 2)) - 1 := dvd_trans (dvd_pow_self 2 (by omega : k ≠ 0)) ih
      have e : a ^ (2 ^ (k - 2)) + 1 = (a ^ (2 ^ (k - 2)) - 1) + 2 := by ring
      rw [e]
      exact dvd_add h1 dvd_rfl
    rw [show (2 : ℕ) ^ (k + 1 - 2) = 2 ^ (k - 2) * 2 by rw [show k + 1 - 2 = k - 2 + 1 by omega, pow_succ],
      pow_mul, pow_succ (2 : ℤ) k]
    rw [show (a ^ (2 ^ (k - 2))) ^ 2 - 1 = (a ^ (2 ^ (k - 2)) - 1) * (a ^ (2 ^ (k - 2)) + 1) by ring]
    exact mul_dvd_mul ih h2
