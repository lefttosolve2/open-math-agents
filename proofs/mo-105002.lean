import OMAStatements.S_mo_105002
import Mathlib

-- Hilbert's Nullstellensatz: MvPolynomial.vanishingIdeal_zeroLocus_eq_radical.

theorem OMA.solution : type_of% @OMA.S_mo_105002.main := by
  intro k _ _ n I
  exact MvPolynomial.vanishingIdeal_zeroLocus_eq_radical I
