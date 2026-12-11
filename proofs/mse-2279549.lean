import OMAStatements.S_mse_2279549
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2279549.main := by
  have key : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Icc (1 : ℕ) N, 1 / (n : ℝ) ^ 3 ≤ 5 / 4 - 1 / (2 * (N : ℝ) * ((N : ℝ) + 1)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (show 1 ≤ k + 1 by omega)]
      have hk0 : (0 : ℝ) < k := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have d1 : (0 : ℝ) < 2 * (k : ℝ) * ((k : ℝ) + 1) := mul_pos (mul_pos two_pos hk0) (by linarith)
      have d2 : (0 : ℝ) < 2 * ((k : ℝ) + 1) * ((k : ℝ) + 1 + 1) := by positivity
      have step : 1 / ((k : ℝ) + 1) ^ 3 ≤ 1 / (2 * (k : ℝ) * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 1 + 1)) := by
        rw [div_sub_div _ _ d1.ne' d2.ne', div_le_div_iff₀ (by positivity) (mul_pos d1 d2)]
        nlinarith [sq_nonneg ((k : ℝ) + 1)]
      push_cast
      linarith
  have h := key 2015 (by norm_num)
  have hpos : (0 : ℝ) < 1 / (2 * ((2015 : ℕ) : ℝ) * (((2015 : ℕ) : ℝ) + 1)) := by positivity
  linarith
