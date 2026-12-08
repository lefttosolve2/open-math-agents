import OMAStatements.S_mse_1505628
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1505628.main := by
  intro n A B hA hB hAB
  have e1 : B * A⁻¹ + 1 = (A + B) * A⁻¹ := by
    rw [add_mul, Matrix.mul_nonsing_inv A hA, add_comm]
  have key : A * (A + B)⁻¹ * B * (A⁻¹ + B⁻¹) = 1 := by
    calc A * (A + B)⁻¹ * B * (A⁻¹ + B⁻¹) = A * (A + B)⁻¹ * (B * A⁻¹ + B * B⁻¹) := by
          rw [mul_assoc _ B, mul_add]
      _ = A * (A + B)⁻¹ * ((A + B) * A⁻¹) := by rw [Matrix.mul_nonsing_inv B hB, e1]
      _ = A * ((A + B)⁻¹ * (A + B)) * A⁻¹ := by simp only [mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hAB, mul_one, Matrix.mul_nonsing_inv A hA]
  exact ⟨Matrix.isUnit_det_of_left_inverse key, Matrix.inv_eq_left_inv key⟩
