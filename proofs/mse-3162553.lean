import OMAStatements.S_mse_3162553
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3162553.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring
