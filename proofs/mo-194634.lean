import OMAStatements.S_mo_194634
import Mathlib

/-!
Chain rule: the derivative of c * exp (-φ y) at x is c * (exp (-φ x) * -d). The second
conjunct is a ring identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_194634.main := by
  intro φ d c x h
  refine ⟨?_, by ring⟩
  exact (((h.neg).exp).const_mul c).congr_deriv (by rw [Pi.neg_apply]; ring)
