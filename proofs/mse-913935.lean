import OMAStatements.S_mse_913935
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_913935.main := by
  intro n A B hA hAB hB h
  apply hB
  have h1 : (A + B) * (A⁻¹ * B) = 0 := by
    rw [add_mul, ← mul_assoc, Matrix.mul_nonsing_inv A hA, one_mul, ← mul_assoc, h, add_neg_cancel]
  have h2 : A⁻¹ * B = 0 := by
    calc A⁻¹ * B = (A + B)⁻¹ * (A + B) * (A⁻¹ * B) := by
          rw [Matrix.nonsing_inv_mul (A + B) hAB, one_mul]
      _ = (A + B)⁻¹ * ((A + B) * (A⁻¹ * B)) := by rw [mul_assoc]
      _ = 0 := by rw [h1, mul_zero]
  calc B = A * A⁻¹ * B := by rw [Matrix.mul_nonsing_inv A hA, one_mul]
    _ = A * (A⁻¹ * B) := by rw [mul_assoc]
    _ = 0 := by rw [h2, mul_zero]
