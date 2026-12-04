import OMAStatements.S_mo_53952
import Mathlib

-- Credit: @Oceanswave

/-!
Hilbert's weak Nullstellensatz in finitely many variables over an algebraically
closed field `K`: an ideal `I` of `MvPolynomial (Fin n) K` is maximal if and only
if it is the vanishing ideal `MvPolynomial.vanishingIdeal K {x}` of a point
`x : Fin n → K`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_53952.main := by
  intro _ _ _ _ _
  exact MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton
