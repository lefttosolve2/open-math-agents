import OMAStatements.S_arxiv_2301_13351

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_13351.main := by
  intro n _ _ M G Δt κ hM _ hΔt hκ
  letI := Matrix.instPartialOrder (n := n) (𝕜 := ℝ)
  letI := Matrix.instIsOrderedAddMonoid (n := n) (𝕜 := ℝ)
  letI := Matrix.instNonnegSpectrumClass (n := n) (𝕜 := ℝ)
  letI := Matrix.instStarOrderedRing (n := n) (𝕜 := ℝ)
  dsimp only
  set S : Matrix n n ℝ := CFC.sqrt M
  set c : ℝ := (Δt * κ)⁻¹
  have hM_psd : M.PosSemidef := hM.posSemidef
  have hS_psd : S.PosSemidef := by
    have h := CFC.sqrt_nonneg M
    exact Matrix.nonneg_iff_posSemidef.mp h
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM_psd.nonneg
  have hS_det_ne : S.det ≠ 0 := by
    intro h0
    have hdet := congrArg Matrix.det hS_sq
    rw [Matrix.det_mul, h0, zero_mul] at hdet
    linarith [hM.det_pos]
  have hS_det_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_det_ne
  have hS_unit : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr hS_det_unit
  have hS_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det_unit
  have hconj : S * (1 + c • ((G⁻¹)ᵀ * M * G⁻¹ * M)) * S⁻¹ =
      1 + c • (S * (G⁻¹)ᵀ * M * G⁻¹ * S) := by
    rw [mul_add, add_mul, mul_one, hS_inv, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    calc
      S * ((G⁻¹)ᵀ * M * G⁻¹ * M) * S⁻¹
          = S * ((G⁻¹)ᵀ * M * G⁻¹ * (S * S)) * S⁻¹ := by rw [hS_sq]
      _ = S * (G⁻¹)ᵀ * M * G⁻¹ * S * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = S * (G⁻¹)ᵀ * M * G⁻¹ * S := by rw [hS_inv, mul_one]
  have hS_sym : Sᵀ = S := by
    have h := hS_psd.isHermitian.eq
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hquad : (S * (G⁻¹)ᵀ * M * G⁻¹ * S).PosSemidef := by
    have heq : S * (G⁻¹)ᵀ * M * G⁻¹ * S = (G⁻¹ * S)ᴴ * M * (G⁻¹ * S) := by
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hS_sym,
        Matrix.mul_assoc]
    rw [heq]
    exact hM_psd.conjTranspose_mul_mul_same (G⁻¹ * S)
  have hc : 0 < c := inv_pos.mpr (mul_pos hΔt hκ)
  have hB : (1 + c • (S * (G⁻¹)ᵀ * M * G⁻¹ * S)).PosDef :=
    Matrix.PosDef.one.add_posSemidef (hquad.smul hc.le)
  exact ⟨hS_unit, hconj, hB⟩
