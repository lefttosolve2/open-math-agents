import OMAStatements.S_mse_2944327
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2944327.main := by
  intro n A hA hA1
  have h1 : (A + 1)⁻¹ * (A + 1) = 1 := Matrix.nonsing_inv_mul (A + 1) hA1
  have h3 : (A + 1) * (A + 1)⁻¹ = 1 := Matrix.mul_nonsing_inv (A + 1) hA1
  have h2 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hc : A * (A + 1)⁻¹ = (A + 1)⁻¹ * A := by
    have e1 : A * (A + 1)⁻¹ = (A + 1) * (A + 1)⁻¹ - (A + 1)⁻¹ := by
      rw [add_mul, one_mul, add_sub_cancel_right]
    have e2 : (A + 1)⁻¹ * A = (A + 1)⁻¹ * (A + 1) - (A + 1)⁻¹ := by
      rw [mul_add, mul_one, add_sub_cancel_right]
    rw [e1, e2, h3, h1]
  apply Matrix.inv_eq_left_inv
  rw [hc, mul_assoc, mul_add, mul_one, h2, h1]
