import OMAStatements.S_mse_2787517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2787517.main := by
  intro x h2 h3 h4 h6
  have a : (3 : ℝ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm h3)
  have b : (4 : ℝ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm h4)
  have c : (2 : ℝ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  have d : (6 : ℝ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm h6)
  have e : 1 - x / (3 - x) + x / (4 - x) = (2 - x) * (6 - x) / ((3 - x) * (4 - x)) := by
    field_simp
    ring
  rw [e]
  field_simp
  ring
