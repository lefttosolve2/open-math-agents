import OMAStatements.S_mo_312208
import Mathlib

/-!
Proof of mo-312208. The resolvent cubic is monic of degree 3, so Mathlib's
`Polynomial.discr_of_degree_eq_three` expresses its discriminant through its coefficients;
substituting the elementary symmetric functions of the roots, the identity is a polynomial
identity checked by `ring`.
-/

open OMA.S_mo_312208 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_312208.main := by
  intro a r₁ r₂ r₃ r₄
  have key : ∀ b c d e : ℂ, (res a b c d e).discr =
      (-c) ^ 2 * (b * d - 4 * a * e) ^ 2 - 4 * 1 * (b * d - 4 * a * e) ^ 3
        - 4 * (-c) ^ 3 * (4 * a * c * e - a * d ^ 2 - b ^ 2 * e)
        - 27 * 1 ^ 2 * (4 * a * c * e - a * d ^ 2 - b ^ 2 * e) ^ 2
        + 18 * 1 * (-c) * (b * d - 4 * a * e) * (4 * a * c * e - a * d ^ 2 - b ^ 2 * e) := by
    intro b c d e
    have hdeg : (res a b c d e).degree = 3 := by
      unfold res; compute_degree!
    rw [discr_of_degree_eq_three hdeg]
    unfold res
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X,
      coeff_C_mul_X_pow, coeff_C_mul_X]
    norm_num
  rw [key]
  ring
