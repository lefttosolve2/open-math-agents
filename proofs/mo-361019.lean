import OMAStatements.S_mo_361019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_361019.main := by

  intro R _ a b
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp [OMA.S_mo_361019.jacobian, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply]
  ring
