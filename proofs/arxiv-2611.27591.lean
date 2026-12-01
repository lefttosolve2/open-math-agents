import OMAStatements.S_arxiv_2611_27591

-- Problem: arxiv-2611.27591
-- Schur complement: det M = det A * det S with S = D - B^H A^-1 B (1x1), so S > 0; Matrix.PosDef.fromBlocks11 gives M PSD, and det M != 0 makes it PD.

open OMA.S_arxiv_2611_27591
open scoped ComplexOrder
open scoped ComplexOrder Matrix

theorem mainProof :
    ∀ (n : ℕ) (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ),
      M.IsHermitian → 0 < M.det → M.toBlocks₁₁.PosDef → M.PosDef := by
  intro n M hM hdet hA
  classical
  set A := M.toBlocks₁₁ with hAdef
  set B := M.toBlocks₁₂
  set D := M.toBlocks₂₂
  have hC : M.toBlocks₂₁ = Bᴴ := by
    have h := hM
    rw [← Matrix.fromBlocks_toBlocks M, Matrix.isHermitian_fromBlocks_iff] at h
    exact h.2.1.symm
  have hMe : M = Matrix.fromBlocks A B Bᴴ D := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    rw [hC]
  have hAdet : IsUnit A.det := isUnit_iff_ne_zero.mpr (hA.det_pos).ne'
  letI : Invertible A := Matrix.invertibleOfIsUnitDet A hAdet
  set Sc := D - Bᴴ * A⁻¹ * B with hSc
  have hdetM : M.det = A.det * Sc.det := by
    rw [hMe, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  have hScdet : 0 < Sc.det := by
    have hA0 := hA.det_pos
    rw [hdetM] at hdet
    exact (pos_iff_pos_of_mul_pos hdet).mp hA0
  have hScH : Sc.IsHermitian := by
    have h := hM
    rw [hMe, Matrix.IsHermitian.fromBlocks₁₁ _ _ hA.1] at h
    exact h
  have hScPSD : Sc.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hScH, fun x => ?_⟩
    have hs : Sc.det = Sc () () := Matrix.det_unique Sc
    have hs0 : 0 ≤ Sc () () := hs ▸ hScdet.le
    simp only [dotProduct, Matrix.mulVec, Fintype.univ_unit, Finset.sum_singleton, Pi.star_apply]
    have : star (x ()) * (Sc () () * x ()) = Sc () () * (star (x ()) * x ()) := by ring
    rw [this]
    exact mul_nonneg hs0 (star_mul_self_nonneg (x ()))
  have hPSD : M.PosSemidef := by
    rw [hMe]; exact (Matrix.PosDef.fromBlocks₁₁ B D hA).mpr hScPSD
  exact hPSD.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet.ne'))

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27591.main := mainProof
