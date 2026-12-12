import OMAStatements.S_mse_939578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_939578.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.Icc_self]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    push_cast
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ k by linarith)
    have ht := Real.sq_sqrt (show (0 : ℝ) ≤ (k : ℝ) + 1 by linarith)
    have s0 := Real.sqrt_nonneg (k : ℝ)
    have t0 := Real.sqrt_nonneg ((k : ℝ) + 1)
    have hsq : ((2 * (k : ℝ) - 1) * √((k : ℝ) + 1)) ^ 2 ≤ (2 * (k : ℝ) * √(k : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, ht, hs]
      nlinarith
    have hB : 0 ≤ 2 * (k : ℝ) * √(k : ℝ) := by positivity
    have hAB : (2 * (k : ℝ) - 1) * √((k : ℝ) + 1) ≤ 2 * (k : ℝ) * √(k : ℝ) := by
      nlinarith [hsq, hB]
    nlinarith [ih, hAB]
