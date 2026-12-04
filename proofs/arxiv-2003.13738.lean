import OMAStatements.S_arxiv_2003_13738

namespace OMA.P_arxiv_2003_13738

open OMA.S_arxiv_2003_13738 Matrix

theorem solution : type_of% @OMA.S_arxiv_2003_13738.main := by
  intro K ι _ _ _ M p c hp hc hM hE
  dsimp only
  let φ : Matrix ι ι K := (p⁻¹ / c) • (M⁻¹)ᵀ
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
  have hφ_inv : φ⁻¹ = (c * p) • Mᵀ := by
    apply Matrix.inv_eq_right_inv
    dsimp only [φ]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.transpose_mul, hM_mul,
      Matrix.transpose_one]
    have hsc : p⁻¹ / c * (c * p) = 1 := by field_simp [hp, hc]
    rw [hsc, one_smul]
  have h1mφ_inv_det : (1 - φ)⁻¹.det = ((1 - φ).det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hsec : 1 - p⁻¹ • φ⁻¹ = (1 - c • M)ᵀ := by
    rw [hφ_inv, smul_smul]
    have hsc : p⁻¹ * (c * p) = c := by field_simp [hp]
    rw [hsc, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
  rw [Matrix.det_mul, h1mφ_inv_det, hsec, Matrix.det_transpose]
  unfold eulerValue
  dsimp only [φ]
  rw [div_eq_inv_mul]

end OMA.P_arxiv_2003_13738

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13738.main :=
  OMA.P_arxiv_2003_13738.solution
