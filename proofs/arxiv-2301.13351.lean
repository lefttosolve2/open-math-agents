import OMAStatements.S_arxiv_2301_13351
import Mathlib

/-!
`S = √M` is positive semidefinite, hence symmetric, with `S * S = M`; it is invertible because
`det M = (det S)^2 ≠ 0`. Then `S A S⁻¹ = 1 + c • (S X M S⁻¹) = 1 + c • (S X S)` since `M S⁻¹ = S`.
Finally `S (G⁻¹)ᵀ M G⁻¹ S = (G⁻¹ S)ᴴ M (G⁻¹ S)` is positive semidefinite, so `B` is positive definite.
-/

open Matrix in
open scoped MatrixOrder in
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_13351.main := by
  intro n _ _ M G Δt κ hM _ hΔt hκ S c A B
  have hM0 : 0 ≤ M := Matrix.nonneg_iff_posSemidef.mpr hM.posSemidef
  have hSS : S * S = M := CFC.sqrt_mul_sqrt_self M hM0
  have hS0 : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hST : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS0.isHermitian
  have hdet : IsUnit S.det := by
    have hMu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    rw [← hSS, Matrix.det_mul] at hMu
    exact isUnit_of_mul_isUnit_left hMu
  have hSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have hMS : M * S⁻¹ = S := by
    rw [← hSS, Matrix.mul_assoc, hSinv, Matrix.mul_one]
  have hc : 0 ≤ (Δt * κ)⁻¹ := by positivity
  refine ⟨(Matrix.isUnit_iff_isUnit_det S).mpr hdet, ?_, ?_⟩
  · show S * (1 + c • ((G⁻¹)ᵀ * M * G⁻¹ * M)) * S⁻¹ = 1 + c • (S * (G⁻¹)ᵀ * M * G⁻¹ * S)
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSinv, mul_smul_comm, smul_mul_assoc]
    simp only [Matrix.mul_assoc]
    rw [hMS]
  · show (1 + c • (S * (G⁻¹)ᵀ * M * G⁻¹ * S)).PosDef
    have hE : S * (G⁻¹)ᵀ * M * G⁻¹ * S = (G⁻¹ * S)ᴴ * M * (G⁻¹ * S) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hST]
      simp only [Matrix.mul_assoc]
    rw [hE]
    exact Matrix.PosDef.one.add_posSemidef
      ((hM.posSemidef.conjTranspose_mul_mul_same _).smul hc)
