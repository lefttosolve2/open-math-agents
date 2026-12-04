import OMAStatements.S_arxiv_2301_13351

namespace OMA.P_arxiv_2301_13351

open OMA.S_arxiv_2301_13351 Matrix
open scoped MatrixOrder

theorem solution : type_of% @OMA.S_arxiv_2301_13351.main := by
  intro n _ _ M G Δt κ hM hG hΔt hκ
  dsimp only
  let S : Matrix n n ℝ := CFC.sqrt M
  let c : ℝ := (Δt * κ)⁻¹
  let A : Matrix n n ℝ := 1 + c • ((G⁻¹)ᵀ * M * G⁻¹ * M)
  let B : Matrix n n ℝ := 1 + c • (S * (G⁻¹)ᵀ * M * G⁻¹ * S)
  have hM_nn : (0 : Matrix n n ℝ) ≤ M := hM.posSemidef.nonneg
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM_nn
  have hS_nn : (0 : Matrix n n ℝ) ≤ S := CFC.sqrt_nonneg M
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hS_nn
  have hM_unit : IsUnit M := hM.isUnit
  have hS_unit : IsUnit S := isUnit_of_mul_isUnit_left (hS_sq.symm ▸ hM_unit)
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)
  have hMSinv : M * S⁻¹ = S := by
    calc M * S⁻¹ = (S * S) * S⁻¹ := by rw [hS_sq]
      _ = S * (S * S⁻¹) := Matrix.mul_assoc S S S⁻¹
      _ = S := by rw [hSSinv, Matrix.mul_one]
  have hconj : S * A * S⁻¹ = B := by
    dsimp only [A, B]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSSinv,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    simp only [Matrix.mul_assoc, hMSinv]
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hB_pd : B.PosDef := by
    have hquad : S * (G⁻¹)ᵀ * M * G⁻¹ * S = (G⁻¹ * S)ᴴ * M * (G⁻¹ * S) := by
      have hconjT : (G⁻¹ * S)ᴴ = S * (G⁻¹)ᵀ := by
        rw [Matrix.conjTranspose_mul]
        have hS_h : Sᴴ = S := hS_psd.isHermitian
        have hG_h : (G⁻¹)ᴴ = (G⁻¹)ᵀ := rfl
        rw [hS_h, hG_h]
      rw [hconjT]
      simp only [Matrix.mul_assoc]
    have hterm_psd : (c • (S * (G⁻¹)ᵀ * M * G⁻¹ * S)).PosSemidef := by
      rw [hquad]
      exact (hM.posSemidef.conjTranspose_mul_mul_same (G⁻¹ * S)).smul hc_nn
    exact Matrix.PosDef.one.add_posSemidef hterm_psd
  exact ⟨hS_unit, hconj, hB_pd⟩

end OMA.P_arxiv_2301_13351

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_13351.main :=
  OMA.P_arxiv_2301_13351.solution
