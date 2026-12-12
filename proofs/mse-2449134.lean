import OMAStatements.S_mse_2449134
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2449134.main := by
  intro n
  induction n with
  | zero =>
    first
    | (simp; done)
    | (rw [Finset.Icc_eq_empty_of_lt (show (0 : ℕ) < 1 by norm_num)]; simp)
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega), ih]
    push_cast
    have h1 : (0 : ℝ) < 2 * (m : ℝ) ^ 2 + 2 * m + 1 := by positivity
    have h2 : (0 : ℝ) < 2 * ((m : ℝ) + 1) ^ 2 + 2 * ((m : ℝ) + 1) + 1 := by positivity
    have h3 : (0 : ℝ) < ((m : ℝ) + 1) ^ 4 + 1 / 4 := by positivity
    first
    | (field_simp; ring)
    | field_simp
