import OMAStatements.S_mse_369882
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_369882.main := by
  have hk : ∀ k : ℕ, 4 ≤ k → k ^ 4 ≤ 4 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
      have h1r : ((m:ℝ) + 1) ^ 4 ≤ 4 * (m:ℝ) ^ 4 := by
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m - 4) (by positivity : (0:ℝ) ≤ (m:ℝ) ^ 3), mul_nonneg (by linarith : (0:ℝ) ≤ m - 4) (by positivity : (0:ℝ) ≤ (m:ℝ) ^ 2), mul_nonneg (by linarith : (0:ℝ) ≤ m - 4) (by positivity : (0:ℝ) ≤ (m:ℝ))]
      have h1 : (m + 1) ^ 4 ≤ 4 * m ^ 4 := by exact_mod_cast h1r
      calc (m + 1) ^ 4 ≤ 4 * m ^ 4 := h1
        _ ≤ 4 * 4 ^ m := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (m + 1) := by ring
  intro n
  rcases lt_or_ge n 3 with hn | hn
  · interval_cases n <;> norm_num [Nat.factorial]
  · induction n, hn using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ m hm ih =>
      rw [Nat.factorial_succ, mul_pow]
      calc (m + 1) ^ 4 * m.factorial ^ 4 ≤ 4 ^ (m + 1) * 2 ^ (m * (m + 1)) := Nat.mul_le_mul (hk (m + 1) (by omega)) ih
        _ = 2 ^ ((m + 1) * (m + 1 + 1)) := by
          rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
          congr 1
          ring
