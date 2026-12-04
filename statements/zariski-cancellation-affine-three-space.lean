import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Complex.Basic

/-!
# Zariski cancellation problem for affine 3-space over ℂ

Source: https://arxiv.org/abs/2208.14736
Credit: @mjsechrest2

The Zariski cancellation problem asks whether an affine variety `X` is determined
by `X × 𝔸¹`.  In dimension three over `ℂ` the question is open: if `A` is a
commutative `ℂ`-algebra and the polynomial ring `A[T]` is isomorphic to
`ℂ[x₁, x₂, x₃, x₄]`, must `A` be isomorphic to `ℂ[x₁, x₂, x₃]`?

Here `Polynomial A` is `A[T]`, and `MvPolynomial (Fin n) ℂ` is the polynomial
ring in `n` variables over `ℂ`.  Following the source, `isomorphic` means
isomorphic as `ℂ`-algebras, so both isomorphisms are `AlgEquiv`s over `ℂ`.
Cancellation is known for `𝔸¹` and `𝔸²` in characteristic zero, and fails in
positive characteristic in every dimension at least three and over `ℂ` in
dimension four; dimension three over `ℂ` remains open.

Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.
-/

namespace OMA.S_zariski_cancellation_affine_three_space

/-- Zariski cancellation in dimension three over `ℂ`: if `A[T]` is isomorphic
to a polynomial ring in four variables over `ℂ`, then `A` is isomorphic to a
polynomial ring in three variables over `ℂ`. -/
theorem main : ∀ (A : Type*) [CommRing A] [Algebra ℂ A],
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) := by
  sorry

end OMA.S_zariski_cancellation_affine_three_space
