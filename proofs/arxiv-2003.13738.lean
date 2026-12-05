import OMAStatements.S_arxiv_2003_13738
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13738.main := by
  intro K ι _ _ _ M p c hp hc hM hne
  have hinv : ((p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹ = (p * c) • Mᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM), Matrix.transpose_one]
    have h1 : p⁻¹ / c * (p * c) = 1 := by field_simp
    rw [h1, one_smul]
  have hB : (1 : Matrix ι ι K) - p⁻¹ • ((p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹ = (1 - c • M)ᵀ := by
    rw [hinv, smul_smul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
    have h2 : p⁻¹ * (p * c) = c := by field_simp
    rw [h2]
  show _ = ((1 - (p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹ * (1 - p⁻¹ • ((p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹)).det
  rw [hB, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  simp only [OMA.S_arxiv_2003_13738.eulerValue]
  rw [div_eq_inv_mul]
