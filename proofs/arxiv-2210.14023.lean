import OMAStatements.S_arxiv_2210_14023

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace OMA.P_arxiv_2210_14023
open OMA.S_arxiv_2210_14023

private lemma cfc_sqrt_posDef {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosDef) :
    (CFC.sqrt M).PosDef ∧ CFC.sqrt M * CFC.sqrt M = M := by
  have hnn : 0 ≤ M := Matrix.nonneg_iff_posSemidef.mpr hM.posSemidef
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hnn
  have hS_nn : 0 ≤ CFC.sqrt M := CFC.sqrt_nonneg M
  have hS_psd : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp hS_nn
  have hS_unit : IsUnit (CFC.sqrt M) := by
    have hM_unit : IsUnit M := hM.isUnit
    rw [← hsq] at hM_unit
    exact isUnit_of_mul_isUnit_left hM_unit
  have hS_pd : (CFC.sqrt M).PosDef := hS_psd.posDef_iff_isUnit.mpr hS_unit
  exact ⟨hS_pd, hsq⟩

theorem solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ), A.PosDef → B.PosDef →
    ∃ U ∈ unitary (Matrix ι ι ℂ),
      geometricMean A B = CFC.sqrt A * U * CFC.sqrt B := by
  intro ι _ _ A B hA hB
  set P := CFC.sqrt A
  set Q := CFC.sqrt B
  obtain ⟨hP_pd, hP_sq⟩ := cfc_sqrt_posDef hA
  obtain ⟨hQ_pd, hQ_sq⟩ := cfc_sqrt_posDef hB
  have hP_herm : Pᴴ = P := hP_pd.isHermitian
  have hQ_herm : Qᴴ = Q := hQ_pd.isHermitian
  have hP_inv_herm : (P⁻¹)ᴴ = P⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hP_herm]
  have hQ_inv_herm : (Q⁻¹)ᴴ = Q⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hQ_herm]
  have hP_mul_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (hP_pd.isUnit.map Matrix.detMonoidHom)
  have hP_inv_mul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (hP_pd.isUnit.map Matrix.detMonoidHom)
  have hQ_mul_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (hQ_pd.isUnit.map Matrix.detMonoidHom)
  have hQ_inv_mul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q (hQ_pd.isUnit.map Matrix.detMonoidHom)
  have hC_pd : (P⁻¹ * B * P⁻¹).PosDef := by
    have h1 : (P⁻¹)ᴴ * B * P⁻¹ = P⁻¹ * B * P⁻¹ := by rw [hP_inv_herm]
    rw [← h1]
    exact hB.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hP_pd.isUnit))
  set M := CFC.sqrt (P⁻¹ * B * P⁻¹)
  obtain ⟨hM_pd, hM_sq⟩ := cfc_sqrt_posDef hC_pd
  have hM_herm : Mᴴ = M := hM_pd.isHermitian
  have hM_inv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (hM_pd.isUnit.map Matrix.detMonoidHom)
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (hM_pd.isUnit.map Matrix.detMonoidHom)
  let U : Matrix ι ι ℂ := M * P * Q⁻¹
  have hU_star : star U = Q⁻¹ * P * M := by
    change (M * P * Q⁻¹)ᴴ = Q⁻¹ * P * M
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ_inv_herm, hP_herm, hM_herm,
      Matrix.mul_assoc]
  have hU_mul_star : U * star U = 1 := by
    rw [hU_star]
    have hBinv : Q⁻¹ * Q⁻¹ = B⁻¹ := by
      rw [← Matrix.mul_inv_rev, hQ_sq]
    have hmid : P * (Q⁻¹ * Q⁻¹) * P = M⁻¹ * M⁻¹ := by
      have h1 : (P⁻¹ * B * P⁻¹) * (P * B⁻¹ * P) = 1 := by
        have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (hB.isUnit.map Matrix.detMonoidHom)
        calc (P⁻¹ * B * P⁻¹) * (P * B⁻¹ * P)
            = P⁻¹ * B * (P⁻¹ * P) * B⁻¹ * P := by simp only [Matrix.mul_assoc]
          _ = P⁻¹ * (B * B⁻¹) * P := by rw [hP_inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hBB, Matrix.mul_one, hP_inv_mul]
      have h2 : (M * M) * (M⁻¹ * M⁻¹) = 1 := by
        calc (M * M) * (M⁻¹ * M⁻¹)
            = M * (M * M⁻¹) * M⁻¹ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hM_mul_inv, Matrix.mul_one, hM_mul_inv]
      rw [hBinv]
      have h3 : (M * M) * (P * B⁻¹ * P) = (M * M) * (M⁻¹ * M⁻¹) := by
        rw [h2, hM_sq, h1]
      have h4 := congrArg (fun X => (M⁻¹ * M⁻¹) * X) h3
      have hMM_inv : (M⁻¹ * M⁻¹) * (M * M) = 1 := by
        calc (M⁻¹ * M⁻¹) * (M * M)
            = M⁻¹ * (M⁻¹ * M) * M := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hM_inv_mul, Matrix.mul_one, hM_inv_mul]
      simpa only [← Matrix.mul_assoc, hMM_inv, Matrix.one_mul] using h4
    calc (M * P * Q⁻¹) * (Q⁻¹ * P * M)
        = M * (P * (Q⁻¹ * Q⁻¹) * P) * M := by simp only [Matrix.mul_assoc]
      _ = M * (M⁻¹ * M⁻¹) * M := by rw [hmid]
      _ = (M * M⁻¹) * (M⁻¹ * M) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hM_mul_inv, hM_inv_mul, Matrix.mul_one]
  have hstar_mul_U : star U * U = 1 := by
    rw [hU_star]
    calc (Q⁻¹ * P * M) * (M * P * Q⁻¹)
        = Q⁻¹ * (P * (M * M) * P) * Q⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * ((P * P⁻¹) * B * (P⁻¹ * P)) * Q⁻¹ := by
            rw [hM_sq]; simp only [Matrix.mul_assoc]
      _ = (Q⁻¹ * Q) * (Q * Q⁻¹) := by
            rw [hP_mul_inv, hP_inv_mul, Matrix.one_mul, Matrix.mul_one, ← hQ_sq]
            simp only [Matrix.mul_assoc]
            rfl
      _ = 1 := by rw [hQ_inv_mul, hQ_mul_inv, Matrix.mul_one]
  refine ⟨U, ⟨hstar_mul_U, hU_mul_star⟩, ?_⟩
  unfold geometricMean
  dsimp only [U, M, P, Q]
  calc P * M * P = P * M * P * (Q⁻¹ * Q) := by rw [hQ_inv_mul, Matrix.mul_one]
    _ = P * (M * P * Q⁻¹) * Q := by simp only [Matrix.mul_assoc]

end OMA.P_arxiv_2210_14023

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14023.main := OMA.P_arxiv_2210_14023.solution
