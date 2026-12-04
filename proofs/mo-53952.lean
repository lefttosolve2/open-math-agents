import OMAStatements.S_mo_53952
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_53952.main := by
  intro K _ _ n I
  exact MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton
