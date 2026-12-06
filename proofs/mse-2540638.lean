import OMAStatements.S_mse_2540638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2540638.main := by
  intro x
  constructor
  · intro h
    rcases lt_trichotomy x 1 with hx | hx | hx
    · have h3 : (3 : ℝ) ^ x < 3 ^ (1 : ℝ) := (Real.rpow_lt_rpow_left_iff (by norm_num)).mpr hx
      rw [Real.rpow_one] at h3
      linarith
    · exact hx
    · have h3 : (3 : ℝ) ^ (1 : ℝ) < 3 ^ x := (Real.rpow_lt_rpow_left_iff (by norm_num)).mpr hx
      rw [Real.rpow_one] at h3
      linarith
  · rintro rfl
    norm_num
