import OMAStatements.S_mse_61812
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_61812.main := by
  intro x
  constructor
  · intro h
    have h5 : 0 < (5 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
    have key : (3 / 5 : ℝ) ^ x + (4 / 5 : ℝ) ^ x = 1 := by
      rw [Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
        ← add_div, h, div_self h5.ne']
    have mono : ∀ b : ℝ, 0 < b → b < 1 → ∀ y z : ℝ, y < z → b ^ z < b ^ y := by
      intro b h0 h1 y z hyz
      first
      | exact Real.rpow_lt_rpow_of_exponent_gt h0 h1 hyz
      | exact (Real.rpow_lt_rpow_left_iff_of_base_lt_one h0 h1).mpr hyz
    have e3 : (3 / 5 : ℝ) ^ (2 : ℝ) = 9 / 25 := by rw [Real.rpow_two]; norm_num
    have e4 : (4 / 5 : ℝ) ^ (2 : ℝ) = 16 / 25 := by rw [Real.rpow_two]; norm_num
    rcases lt_trichotomy x 2 with hlt | heq | hgt
    · have a := mono (3 / 5) (by norm_num) (by norm_num) x 2 hlt
      have b := mono (4 / 5) (by norm_num) (by norm_num) x 2 hlt
      rw [e3] at a
      rw [e4] at b
      linarith
    · exact heq
    · have a := mono (3 / 5) (by norm_num) (by norm_num) 2 x hgt
      have b := mono (4 / 5) (by norm_num) (by norm_num) 2 x hgt
      rw [e3] at a
      rw [e4] at b
      linarith
  · rintro rfl
    rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]
    norm_num
