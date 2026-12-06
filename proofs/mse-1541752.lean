import OMAStatements.S_mse_1541752
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1541752.main := by
  intro n C c v hC hv h
  have h1 : Matrix.mulVec C.transpose (Matrix.mulVec C v) = v := by
    rw [Matrix.mulVec_mulVec, hC, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul] at h1
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h1
    exact hv h1.symm
  calc Matrix.mulVec C.transpose v = (c⁻¹ * c) • (Matrix.mulVec C.transpose v) := by rw [inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • (c • (Matrix.mulVec C.transpose v)) := by rw [smul_smul]
    _ = c⁻¹ • v := by rw [h1]
