import OMAStatements.S_mse_2531560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2531560.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.Icc_self]
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hf : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) * n := mul_pos (by positivity) (by linarith)
    have k1 : (1 : ℝ) / (((n + 1).factorial : ℕ) : ℝ) ≤ 1 / (((n : ℝ) + 1) * n) := by
      rw [Nat.factorial_succ]
      push_cast
      exact one_div_le_one_div_of_le hpos (mul_le_mul_of_nonneg_left hf (by positivity))
    have e : 1 / ((n : ℝ) + 1) + 1 / (((n : ℝ) + 1) * n) = 1 / n := by
      rw [div_add_div _ _ (by positivity) hpos.ne', div_eq_div_iff (mul_pos (by positivity) hpos).ne' (ne_of_gt (by linarith))]
      ring
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    linarith
