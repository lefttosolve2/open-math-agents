import OMAStatements.S_mo_53952
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_53952.main := by
  intro K _ _ n I
  first
    | exact MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton
    | exact MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := K)
    | exact MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton K
