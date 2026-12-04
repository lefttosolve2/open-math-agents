import OMAStatements.S_arxiv_2003_13738
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13738.main := by
  intro K ι _ _ _ M p c hp hc hM hE
  simp only [OMA.S_arxiv_2003_13738.eulerValue] at hE ⊢
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hinv : ((p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹ = (p * c) • Mᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ hMu, Matrix.transpose_one,
      show p * c * (p⁻¹ / c) = 1 by field_simp, one_smul]
  show (1 - c • M).det / (1 - (p⁻¹ / c) • (M⁻¹)ᵀ).det =
    ((1 - (p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹ * (1 - p⁻¹ • ((p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹)).det
  rw [hinv, smul_smul, show p⁻¹ * (p * c) = c by field_simp, Matrix.det_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    show (1 : Matrix ι ι K) - c • Mᵀ = (1 - c • M)ᵀ by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul],
    Matrix.det_transpose, div_eq_inv_mul]
