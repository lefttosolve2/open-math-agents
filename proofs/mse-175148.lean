import OMAStatements.S_mse_175148
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_175148.main := by
  intro A B hA hB
  have eA : Real.cos A * Real.tan A = Real.sin A := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have eB : Real.cos B * Real.tan B = Real.sin B := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hcos : Real.cos (A - B) = Real.cos A * Real.cos B * (1 + Real.tan A * Real.tan B) := by
    rw [Real.cos_sub]
    linear_combination (-(Real.cos B * Real.tan B)) * eA - Real.sin A * eB
  have hsin : Real.sin (A + B) = Real.cos A * Real.cos B * (Real.tan A + Real.tan B) := by
    rw [Real.sin_add]
    linear_combination (-Real.cos B) * eA - Real.cos A * eB
  rw [hsin, hcos, mul_div_mul_left _ _ (mul_ne_zero hA hB)]
