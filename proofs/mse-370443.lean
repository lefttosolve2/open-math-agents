import OMAStatements.S_mse_370443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_370443.main := by
  intro x n hx hn
  induction n, hn using Nat.le_induction with
  | base =>
    have e : (1 + x) ^ 2 = 1 + 2 * x + x ^ 2 := by ring
    rw [e]
    norm_num
  | succ k hk ih =>
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h0 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    have h1 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * x ^ 3 := mul_nonneg (div_nonneg h0 (by norm_num)) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 + x)
    rw [pow_succ (1 + x) k]
    push_cast
    nlinarith
