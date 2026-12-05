import OMAStatements.S_mo_368982
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_368982.main := by
  intro p q r
  rw [MvPolynomial.ext_iff]
  simp only [coeff_add, coeff_zero, coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_same]
