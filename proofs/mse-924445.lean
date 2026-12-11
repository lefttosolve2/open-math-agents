import OMAStatements.S_mse_924445
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_924445.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hne : (n : ℝ) ≠ 0 := hpos.ne'
    have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      field_simp
      ring
    have key : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
      rw [h]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith
