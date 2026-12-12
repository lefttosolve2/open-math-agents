import OMAStatements.S_mse_314137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_314137.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    refine ⟨?_, by simp⟩
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num
    linarith
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) by positivity)
    rw [Real.log_div (by positivity) hne] at h1
    have e1 : ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
      rw [div_sub_one hne]
      ring
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) by positivity)
    rw [Real.log_div hn'.ne' hne] at h2
    have e2 : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
      rw [div_sub_one hne]
      ring
    have r1 : (1 : ℝ) + ((n : ℝ) + 1) = (n : ℝ) + 1 + 1 := by ring
    have r0 : (1 : ℝ) + n = (n : ℝ) + 1 := by ring
    rw [r1]
    rw [r0] at ih
    constructor
    · linarith [ih.1]
    · linarith [ih.2]
