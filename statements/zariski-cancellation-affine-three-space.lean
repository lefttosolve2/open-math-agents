import Mathlib

/-!
# Zariski cancellation problem for affine 3-space over ℂ

Source: https://arxiv.org/abs/2208.14736
Credit: @mwhuss

Question (Zariski cancellation problem in dimension 3): if `A` is a commutative
ℂ-algebra such that the polynomial ring `A[T]` is isomorphic to ℂ[x₁,x₂,x₃,x₄],
must `A` be isomorphic to ℂ[x₁,x₂,x₃]? (Isomorphisms are ℂ-algebra isomorphisms.)
-/

namespace OMA.S_zariski_cancellation_affine_three_space

theorem main :
    ∀ (A : Type*) [CommRing A] [Algebra ℂ A],
      Nonempty (MvPolynomial (Fin 1) A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
        Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) := by
  sorry

end OMA.S_zariski_cancellation_affine_three_space
