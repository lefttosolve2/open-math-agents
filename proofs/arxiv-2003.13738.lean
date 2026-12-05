import OMAStatements.S_arxiv_2003_13738

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13738.main := by
  intro K ι _ _ _ M p c hp hc hM hden
  let φ : Matrix ι ι K := (p⁻¹ / c) • (M⁻¹)ᵀ
  change (1 - c • M).det / (1 - φ).det =
    ((1 - φ)⁻¹ * (1 - p⁻¹ • φ⁻¹)).det
  change (1 - φ).det ≠ 0 at hden
  have htranspose : (M⁻¹)ᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv M hM.isUnit, Matrix.transpose_one]
  have hφinv : φ⁻¹ = (c * p) • Mᵀ := by
    apply Matrix.inv_eq_right_inv
    dsimp only [φ]
    rw [smul_mul_smul, htranspose, ← mul_assoc, div_mul_cancel₀ _ hc,
      inv_mul_cancel₀ hp, one_smul]
  have hscale : p⁻¹ * (c * p) = c := by
    rw [mul_comm c p, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  have hnum : (1 - p⁻¹ • φ⁻¹).det = (1 - c • M).det := by
    rw [hφinv, smul_smul, hscale, ← Matrix.det_transpose (1 - c • M),
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
  rw [Matrix.det_mul, hnum]
  apply (div_eq_iff hden).2
  rw [mul_comm ((1 - φ)⁻¹).det, mul_assoc,
    Matrix.det_nonsing_inv_mul_det _ hden.isUnit, mul_one]
