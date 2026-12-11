import OMAStatements.S_mse_1280996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1280996.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
    rw [Real.log_div (ne_of_gt hk0) (ne_of_gt hk1)] at h
    have e : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
      rw [div_sub_one (ne_of_gt hk1)]
      ring
    linarith [ih, h, e]
