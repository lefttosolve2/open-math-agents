import OMAStatements.S_mse_2486511
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2486511.main := by
  intro n
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by norm_num : ¬ (1 : ℕ) ≤ 0)]
    norm_num
  | succ n ih =>
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h4 : ((n : ℝ) + 4) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 1) ^ 2 + 3 * ((n : ℝ) + 1) ≠ 0 := by positivity
    have e : (3 : ℝ) / (((n : ℝ) + 1) ^ 2 + 3 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 4) := by
      rw [div_sub_div _ _ h1 h4, div_eq_div_iff h3 (mul_ne_zero h1 h4)]
      ring
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    linear_combination e
