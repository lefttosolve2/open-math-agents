import OMAStatements.S_arxiv_2003_13738
import Mathlib

open OMA.S_arxiv_2003_13738 Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13738.main := by
  intro K ι _ _ _ M p c hp hc hM hE
  simp only
  set s : K := p⁻¹ / c with hs
  have hs0 : s ≠ 0 := div_ne_zero (inv_ne_zero hp) hc
  set N := (M⁻¹)ᵀ with hN
  have hdetN : IsUnit N.det := by
    rw [hN, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']
    exact (inv_ne_zero hM).isUnit
  have hNinv : N⁻¹ = Mᵀ := by
    rw [hN, transpose_nonsing_inv, nonsing_inv_nonsing_inv _ (by rw [det_transpose]; exact hM.isUnit)]
  have hφinv : (s • N)⁻¹ = s⁻¹ • Mᵀ := by
    have := inv_smul' N (Units.mk0 s hs0) hdetN
    simp only [Units.smul_def, Units.val_mk0, Units.val_inv_eq_inv_val] at this
    rw [this, hNinv]
  have hscal : p⁻¹ • (s⁻¹ • Mᵀ) = c • Mᵀ := by
    rw [smul_smul]
    congr 1
    rw [hs]
    field_simp
  rw [hφinv, hscal, det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
  have h1 : (1 - c • Mᵀ).det = eulerValue M c := by
    unfold eulerValue
    rw [← det_transpose, transpose_sub, transpose_one, transpose_smul, transpose_transpose]
  rw [h1, div_eq_inv_mul]
  rfl
