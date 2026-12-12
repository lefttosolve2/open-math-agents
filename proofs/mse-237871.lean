import OMAStatements.S_mse_237871
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_237871.main := by
  intro n A v l h hu
  have h1 : Matrix.mulVec (1 - A) v = (1 - l) • v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, h, sub_smul, one_smul]
  have h2 : v = Matrix.mulVec (1 - A)⁻¹ ((1 - l) • v) := by
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  by_cases hl : 1 - l = 0
  · rw [hl, zero_smul, Matrix.mulVec_zero] at h2
    rw [h2, Matrix.mulVec_zero, smul_zero]
  · calc Matrix.mulVec (1 - A)⁻¹ v = (1 / (1 - l)) • ((1 - l) • (Matrix.mulVec (1 - A)⁻¹ v)) := by
          rw [smul_smul, one_div, inv_mul_cancel₀ hl, one_smul]
      _ = (1 / (1 - l)) • v := by rw [← Matrix.mulVec_smul, ← h2]
