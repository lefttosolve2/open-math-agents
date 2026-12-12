import OMAStatements.S_mse_2995409
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2995409.main := by
  intro a b ha hb h1 h2 h3
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · have h := mul_lt_mul_of_neg_left h1 ha'
    rw [mul_one_div_cancel ha] at h
    nlinarith
  · exfalso
    have h := mul_lt_mul_of_pos_left h1 ha'
    rw [mul_one_div_cancel ha] at h
    have ha1 : a < 1 := by nlinarith
    have hb1 : 1 < 1 / a := one_lt_one_div ha' ha1
    have hbpos : 0 < b := by linarith
    have h' := mul_lt_mul_of_pos_left h3 hbpos
    rw [mul_one_div_cancel hb] at h'
    nlinarith
