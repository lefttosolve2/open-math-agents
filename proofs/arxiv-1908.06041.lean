import OMAStatements.S_arxiv_1908_06041
import Mathlib

/-!
The spectrum of a 2x2 matrix is the zero set of det (α - M). For the symmetric matrix
!![p, q; q, p] this determinant factors as (α - p - q) * (α - p + q).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_06041.main := by
  intro a _ k _ α
  have key : ∀ p q : ℂ,
      (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) α - !![p, q; q, p]).det
        = (α - p - q) * (α - p + q) := by
    intro p q
    rw [Matrix.det_fin_two]
    simp [Matrix.algebraMap_matrix_apply]
    ring
  simp only [OMA.S_arxiv_1908_06041.intervalDtN]
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, key, isUnit_iff_ne_zero, not_not,
    mul_eq_zero]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
