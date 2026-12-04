import OMAStatements.S_mo_239063
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_239063.main := by
  intro p A _ _ D x
  rw [Derivation.leibniz_pow]
  have : (p : A) = 0 := CharP.cast_eq_zero A p
  rw [nsmul_eq_mul, this, zero_mul]
