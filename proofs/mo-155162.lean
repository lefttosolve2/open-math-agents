import OMAStatements.S_mo_155162
import Mathlib

/-!
This is Newton's identity for power sums, which is the Mathlib theorem
`MvPolynomial.psum_eq_mul_esymm_sub_sum` applied to the variables `Fin n` over the rationals.
-/

theorem OMA.solution : type_of% @OMA.S_mo_155162.main :=
  fun n k h => MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) ℚ k h
