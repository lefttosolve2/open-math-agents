import OMAStatements.S_arxiv_2003_13738
import Mathlib
open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13738.main := by
  intro K ι _ _ _ M p c hp hc hM hden
  let A : Matrix ι ι K := (M⁻¹)ᵀ
  let q : K := p⁻¹ / c
  have hq : q ≠ 0 := by
    dsimp [q]; exact div_ne_zero (inv_ne_zero hp) hc
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hMi : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hu
  have hM_i : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hu
  have hAd : A.det ≠ 0 := by
    intro hz
    have heq := Matrix.det_nonsing_inv_mul_det M hu
    have heq' : A.det * M.det = 1 := by simpa [A, Matrix.det_transpose] using heq
    rw [hz, zero_mul] at heq'; exact zero_ne_one heq'
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hAd
  have hAinv : A⁻¹ = Mᵀ := by
    have ht : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hu
    rw [show A = (M⁻¹)ᵀ by rfl, Matrix.transpose_nonsing_inv]
    exact Matrix.nonsing_inv_nonsing_inv (Mᵀ) ht
  letI : Invertible q := invertibleOfNonzero hq
  have hφinv : (q • A)⁻¹ = q⁻¹ • Mᵀ := by
    rw [Matrix.inv_smul A q hAu, hAinv]; simp
  have hden' : (1 - q • A).det ≠ 0 := by convert hden using 1 <;> rfl
  have he : (1 - q • A)ᵀ = (M - q • 1) * M⁻¹ := by
    ext i j
    simp [A, Matrix.sub_mul, Matrix.smul_mul, hM_i, Matrix.one_apply]
    by_cases h : i = j
    · subst j; rfl
    · have h' : ¬ j = i := by intro e; exact h e.symm
      simp [h, h']
  have hd1 : (1 - q • A).det = (M - q • 1).det / M.det := by
    rw [← Matrix.det_transpose, he, Matrix.det_mul, div_eq_mul_inv]
    congr 1
    have hh := Matrix.det_nonsing_inv_mul_det M hu
    field_simp [hM]; exact hh
  have hscale : p⁻¹ * q⁻¹ = c := by
    dsimp [q]; field_simp
  have he2 : (1 - p⁻¹ • (q • A)⁻¹)ᵀ = 1 - c • M := by
    rw [hφinv]
    simp only [transpose_sub, transpose_one, transpose_smul]
    ext i j
    simp [Matrix.one_apply]
    rw [← mul_assoc, hscale]
  have hd2 : (1 - p⁻¹ • (q • A)⁻¹).det = (1 - c • M).det := by
    rw [← Matrix.det_transpose, he2]
  simp only [OMA.S_arxiv_2003_13738.eulerValue] at hden ⊢
  dsimp [A, q] at hd1 hd2 hden' ⊢
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, hd2]
  simp [div_eq_mul_inv, hden']
  ac_rfl
