import OMAStatements.S_mo_368982
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_368982.main := by
  intro p q r
  constructor
  · intro h m
    simpa [coeff_pderiv] using congrArg (coeff m) h
  · intro h
    apply MvPolynomial.ext
    intro m
    simpa [coeff_pderiv] using h m
