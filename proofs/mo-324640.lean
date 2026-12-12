import OMAStatements.S_mo_324640
import Mathlib

open MvPolynomial OMA.S_mo_324640

private theorem gMval {K : Type} [Field K] [CharZero K] (a b c d e x y : K) :
    explicitH a b c d e x y = 48 * gM (minorMatrix (cat a b c d e)) x y := by
  simp only [explicitH, gM, minorMatrix, cat, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.det_fin_two, Matrix.submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_324640.main := by
  intro K _ _ a b c d e x y
  refine ⟨gMval a b c d e x y, ?_⟩
  rw [← gMval]
  simp only [hessDet, quartic, pow_succ, pow_zero, one_mul]
  simp [Derivation.leibniz, pderiv_X, pderiv_C, Pi.single_apply]
  simp [explicitH]
  ring
