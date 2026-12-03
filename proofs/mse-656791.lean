import OMAStatements.S_mse_656791
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_656791.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.Icc_self]
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by linarith
    have key : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hpos.ne' (by positivity), div_le_div_iff₀ (by positivity) (mul_pos hpos (by positivity))]
      nlinarith
    linarith
