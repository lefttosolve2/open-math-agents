import OMAStatements.S_mse_193261
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_193261.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1)]
    push_cast
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have key : ((m : ℝ) - 1) / m + 1 / ((m : ℝ) + 1) ^ 2 < ((m : ℝ) + 1 - 1) / ((m : ℝ) + 1) := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
