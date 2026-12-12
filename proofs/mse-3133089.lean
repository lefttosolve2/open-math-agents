import OMAStatements.S_mse_3133089
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3133089.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have h2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    have e : ((m : ℝ) + 1) / ((m : ℝ) + 1 + 1) = 1 - 1 / ((m : ℝ) + 1 + 1) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_self h2.ne']
    have h3 : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
    rw [e]
    linarith
