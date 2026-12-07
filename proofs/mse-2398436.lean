import OMAStatements.S_mse_2398436
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2398436.main := by
  intro x
  have h4 : (4 : ℝ) ^ x = (2 : ℝ) ^ x * (2 : ℝ) ^ x := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h9 : (9 : ℝ) ^ x = (3 : ℝ) ^ x * (3 : ℝ) ^ x := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h25 : (25 : ℝ) ^ x = (5 : ℝ) ^ x * (5 : ℝ) ^ x := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h6 : (6 : ℝ) ^ x = (2 : ℝ) ^ x * (3 : ℝ) ^ x := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h10 : (10 : ℝ) ^ x = (2 : ℝ) ^ x * (5 : ℝ) ^ x := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h15 : (15 : ℝ) ^ x = (3 : ℝ) ^ x * (5 : ℝ) ^ x := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [h4, h9, h25, h6, h10, h15]
  constructor
  · intro h
    have hle : ((2 : ℝ) ^ x - (3 : ℝ) ^ x) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ((3 : ℝ) ^ x - (5 : ℝ) ^ x), sq_nonneg ((2 : ℝ) ^ x - (5 : ℝ) ^ x)]
    have h0 : (2 : ℝ) ^ x - (3 : ℝ) ^ x = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hle (sq_nonneg _))
    by_contra hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have := Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3) hlt
      linarith
    · have := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 3) hgt
      linarith
  · rintro rfl
    norm_num
