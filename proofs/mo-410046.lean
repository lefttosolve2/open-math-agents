import OMAStatements.S_mo_410046
import Mathlib

/-!
These are Newton's identities, which is the Mathlib theorem `MvPolynomial.mul_esymm_eq_sum`
applied to the variable type `Fin n` and the coefficient ring `ℚ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_410046.main :=
  fun n k => MvPolynomial.mul_esymm_eq_sum (Fin n) ℚ k
