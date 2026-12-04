import OMAStatements.S_mse_2245329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2245329.main := by
  intro n M
  have hc : (1 + M) * (1 - M) = (1 - M) * (1 + M) := by noncomm_ring
  by_cases h : IsUnit (1 - M).det
  · calc (1 + M) * (1 - M)⁻¹ = (1 - M)⁻¹ * (1 - M) * (1 + M) * (1 - M)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ h, Matrix.one_mul]
      _ = (1 - M)⁻¹ * ((1 + M) * (1 - M)) * (1 - M)⁻¹ := by
          rw [Matrix.mul_assoc (1 - M)⁻¹ (1 - M), ← hc]
      _ = (1 - M)⁻¹ * (1 + M) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.mul_one]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.mul_zero, Matrix.zero_mul]
