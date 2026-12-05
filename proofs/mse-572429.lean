import OMAStatements.S_mse_572429
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_572429.main := by
  intro n A l v hA hv hAv
  have key : v = l • Matrix.mulVec A⁻¹ v := by
    have h1 := congrArg (Matrix.mulVec A⁻¹) hAv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
  have hl : l ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at key
    exact hv key
  refine ⟨hl, ?_⟩
  calc Matrix.mulVec A⁻¹ v = l⁻¹ • (l • Matrix.mulVec A⁻¹ v) := by
        rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
    _ = l⁻¹ • v := by rw [← key]
