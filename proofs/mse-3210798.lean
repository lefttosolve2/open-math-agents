import OMAStatements.S_mse_3210798
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3210798.main := by
  intro n α hα
  have hP : (α * α.transpose) * (α * α.transpose) = α * α.transpose := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc α.transpose, hα, Matrix.one_mul]
  rw [sq, sub_mul, one_mul, mul_sub, mul_one, hP, sub_self, sub_zero]
