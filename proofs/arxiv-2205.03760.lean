import OMAStatements.S_arxiv_2205_03760

open OMA.S_arxiv_2205_03760

namespace OMA.P_arxiv_2205_03760
end OMA.P_arxiv_2205_03760

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_03760.main := by
  intro m n S γ hγ Q A B
  have hAp : A.PosDef := by
    have h1 : (Sᵀ * S).PosSemidef := by
      have := Matrix.posSemidef_conjTranspose_mul_self S
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    exact Matrix.PosDef.posSemidef_add h1 (Matrix.PosDef.one.smul hγ)
  have hBp : B.PosDef := by
    have h1 : (S * Sᵀ).PosSemidef := by
      have := Matrix.posSemidef_self_mul_conjTranspose S
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    exact Matrix.PosDef.posSemidef_add h1 (Matrix.PosDef.one.smul hγ)
  have hA : IsUnit A := hAp.isUnit
  have hB : IsUnit B := hBp.isUnit
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
  have key : A * Sᵀ = Sᵀ * B := by
    simp [A, B, Q, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  have h3 : Sᵀ * B⁻¹ = A⁻¹ * Sᵀ := by
    calc Sᵀ * B⁻¹ = A⁻¹ * (A * Sᵀ) * B⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAd, Matrix.one_mul]
      _ = A⁻¹ * Sᵀ * (B * B⁻¹) := by rw [key]; simp only [Matrix.mul_assoc]
      _ = A⁻¹ * Sᵀ := by rw [Matrix.mul_nonsing_inv _ hBd, Matrix.mul_one]
  refine ⟨⟨Matrix.mulVec_injective_iff_isUnit.2 hA, Matrix.mulVec_surjective_iff_isUnit.2 hA⟩,
    ⟨Matrix.mulVec_injective_iff_isUnit.2 hB, Matrix.mulVec_surjective_iff_isUnit.2 hB⟩, h3, ?_, ?_⟩
  · intro c
    rw [← h3, ← Matrix.mulVec_mulVec]
    rfl
  · have e1 : (1 : Matrix (Fin m) (Fin m) ℝ) = B * B⁻¹ := (Matrix.mul_nonsing_inv B hBd).symm
    have e2 : S * A⁻¹ * Sᵀ = Q * B⁻¹ := by
      rw [Matrix.mul_assoc, ← h3, ← Matrix.mul_assoc]
    have e3 : B - Q = γ • (1 : Matrix (Fin m) (Fin m) ℝ) := by simp [B]
    calc 1 - S * A⁻¹ * Sᵀ = B * B⁻¹ - Q * B⁻¹ := by rw [e2, ← e1]
      _ = (B - Q) * B⁻¹ := by rw [Matrix.sub_mul]
      _ = γ • B⁻¹ := by rw [e3, Matrix.smul_mul, Matrix.one_mul]
