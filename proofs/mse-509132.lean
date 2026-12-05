import OMAStatements.S_mse_509132
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_509132.main := by
  intro G _ a b hab h
  apply hab
  have h1 : a * b = a⁻¹ := eq_inv_of_mul_eq_one_left h
  have h3 : a * (b * a) = 1 := by rw [← mul_assoc]; exact h
  have h2 : b * a = a⁻¹ := eq_inv_of_mul_eq_one_right h3
  rw [h1, h2]
