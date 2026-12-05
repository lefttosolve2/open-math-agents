import OMAStatements.S_mse_2502560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2502560.main := by
  have key : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / (3 ^ k - 1) ≤ 3 / 16 - (9 / 16) / 3 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [Finset.Icc_self]
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h9 : (9 : ℝ) ≤ 3 ^ n := by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hn : 3 ^ 2 ≤ 3 ^ n)
      have ht : (0 : ℝ) < 3 ^ n := by positivity
      have e : (3 : ℝ) ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ]; ring
      rw [e]
      have e2 : (9 / 16 : ℝ) / 3 ^ n - (9 / 16) / (3 * 3 ^ n) = 3 / (8 * 3 ^ n) := by
        rw [div_sub_div _ _ ht.ne' (mul_pos (by norm_num) ht).ne',
          div_eq_div_iff (mul_pos ht (mul_pos (by norm_num) ht)).ne' (mul_pos (by norm_num) ht).ne']
        ring
      have k : (1 : ℝ) / (3 * 3 ^ n - 1) ≤ 3 / (8 * 3 ^ n) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        linarith
      linarith
  intro n hn
  have h := key n hn
  have : (0 : ℝ) < (9 / 16) / 3 ^ n := by positivity
  linarith
