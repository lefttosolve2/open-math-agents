import OMAStatements.S_mse_4007440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4007440.main := by
  intro G _ h a b
  have ha : a * a = 1 := by simpa using h a 1
  have hab := h a b
  calc a * b = a * b * a * a⁻¹ := by group
    _ = b * a⁻¹ := by rw [hab]
    _ = b * a := by rw [inv_eq_of_mul_eq_one_right ha]
