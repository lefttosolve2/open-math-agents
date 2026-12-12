import OMAStatements.S_mse_521374
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_521374.main := by
  intro x
  constructor
  · intro h
    by_contra hx
    have ht : 9 * x - 4 ≠ 0 := by
      intro h0
      apply hx
      linarith
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have h1 := Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4) hlt
      linarith
    · have h1 := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 4) hgt
      linarith
  · intro h
    rw [h]
    norm_num
