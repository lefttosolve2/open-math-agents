import Mathlib

/-!
# A matrix minimisation problem

Source: https://mathoverflow.net/questions/47076
Credit: @bufoproover

Let A be a complex C⋆-algebra, not necessarily unital, and let a and b be
self-adjoint elements of A. The source would also be happy with the case of
n × n complex matrices, equipped with the operator norm.

Suppose there exist t ∈ ℝ and z ∈ ℂ with |z| = 1 such that
cosh(t)(a² + b²) + sinh(t)(z ab + conj(z) ba) is a contraction. Can one
choose z equal to 1 or −1 and still obtain a contraction for the same a
and b, possibly with a different real value of t? The proposed answer is yes.

A contraction is an element of norm at most 1. Here conj denotes complex
conjugation, and the real hyperbolic coefficients act by scalar
multiplication through the inclusion ℝ → ℂ.
-/

namespace OMA.S_mo_47076

variable {A : Type*} [NonUnitalCStarAlgebra A]

theorem main :
    ∀ (a b : A), IsSelfAdjoint a → IsSelfAdjoint b →
      (∃ (t : ℝ) (z : ℂ), ‖z‖ = 1 ∧
        ‖Complex.ofReal (Real.cosh t) • (a * a + b * b) +
          Complex.ofReal (Real.sinh t) • (z • (a * b) + star z • (b * a))‖ ≤ 1) →
      ∃ (s : ℝ) (w : ℂ), (w = 1 ∨ w = -1) ∧
        ‖Complex.ofReal (Real.cosh s) • (a * a + b * b) +
          Complex.ofReal (Real.sinh s) • (w • (a * b) + star w • (b * a))‖ ≤ 1 := by
  sorry

end OMA.S_mo_47076
