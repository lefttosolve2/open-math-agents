import OMAStatements.S_arxiv_1908_06041
import Mathlib

namespace OMA.PDtN

open scoped Matrix

theorem det_sym (p q α : ℂ) :
    (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) α - !![p, q; q, p]).det
      = (α - p - q) * (α - p + q) := by
  rw [Matrix.det_fin_two]
  simp [Matrix.algebraMap_matrix_apply]
  ring

theorem mem_spectrum_sym (p q α : ℂ) :
    α ∈ spectrum ℂ (!![p, q; q, p] : Matrix (Fin 2) (Fin 2) ℂ) ↔ α = p + q ∨ α = p - q := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, det_sym,
    mul_eq_zero]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (h | h)
    · left; rw [h]; ring
    · right; rw [h]; ring

end OMA.PDtN

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_06041.main := by
  intro a _ha k _h α
  have hM : OMA.S_arxiv_1908_06041.intervalDtN a k
      = !![k * (-Complex.cot (2 * (a : ℂ) * k)), k * (Complex.sin (2 * (a : ℂ) * k))⁻¹;
           k * (Complex.sin (2 * (a : ℂ) * k))⁻¹, k * (-Complex.cot (2 * (a : ℂ) * k))] := rfl
  rw [hM, OMA.PDtN.mem_spectrum_sym]
  constructor
  · rintro (h | h)
    · left; rw [h]; ring
    · right; rw [h]; ring
  · rintro (h | h)
    · left; rw [h]; ring
    · right; rw [h]; ring
