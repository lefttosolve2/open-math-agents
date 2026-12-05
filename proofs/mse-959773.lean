import OMAStatements.S_mse_959773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_959773.main := by
  intro n hn
  have key : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Icc (1 : ℕ) m, 1 / (k : ℝ) ^ 3 ≤ 3 / 2 - 1 / (2 * (m : ℝ) ^ 2) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have step : 1 / ((m : ℝ) + 1) ^ 3 + 1 / (2 * ((m : ℝ) + 1) ^ 2) ≤ 1 / (2 * (m : ℝ) ^ 2) := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (sq_nonneg ((m : ℝ) + 1)) (by linarith : (0 : ℝ) ≤ 3 * m + 1),
          mul_nonneg (mul_nonneg (sq_nonneg ((m : ℝ) + 1)) (sq_nonneg ((m : ℝ) + 1))) (by linarith : (0 : ℝ) ≤ 3 * m + 1)]
      linarith
  have h := key n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < 1 / (2 * (n : ℝ) ^ 2) := div_pos one_pos (by positivity)
  linarith
