import OMAStatements.S_mse_2300299
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2300299.main := by
  intro n hn A B h hA
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have h2 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have h3 : B - A⁻¹ * (B * A) = 1 := by
    calc B - A⁻¹ * (B * A) = A⁻¹ * (A * B - B * A) := by
          rw [mul_sub, ← mul_assoc A⁻¹ A B, h1, one_mul]
      _ = A⁻¹ * A := by rw [h]
      _ = 1 := h1
  have h4 := congrArg Matrix.trace h3
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A⁻¹, mul_assoc, h2, mul_one, sub_self, Matrix.trace_one, Fintype.card_fin] at h4
  norm_cast at h4
  omega
