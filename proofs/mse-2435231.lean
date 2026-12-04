import OMAStatements.S_mse_2435231
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2435231.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (100 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    rw [pow_succ (11 / 10 : ℝ) k]
    nlinarith [mul_le_mul_of_nonneg_left hk' (by linarith : (0 : ℝ) ≤ k)]
