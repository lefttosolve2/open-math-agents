import OMAStatements.S_mse_1104302
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1104302.main := by
  intro m
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    have h1 : (0 : ℚ) < (j : ℚ) + 1 := by positivity
    have h2 : (0 : ℚ) < (j : ℚ) + 1 + 1 := by positivity
    have e : (1 : ℚ) / (((j : ℚ) + 1) * ((j : ℚ) + 1 + 1)) = 1 / ((j : ℚ) + 1) - 1 / ((j : ℚ) + 1 + 1) := by
      rw [div_sub_div _ _ h1.ne' h2.ne']
      congr 1
      ring
    rw [e]
    ring
