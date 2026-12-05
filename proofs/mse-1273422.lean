import OMAStatements.S_mse_1273422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1273422.main := by
  intro n hn x hx
  induction n, hn using Nat.le_induction with
  | base => norm_num; nlinarith [pow_pos hx 3]
  | succ k hk ih =>
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ]
    push_cast
    nlinarith [mul_lt_mul_of_pos_right ih (show (0 : ℝ) < 1 + x by linarith), pow_pos hx 3, mul_pos hx hx]
