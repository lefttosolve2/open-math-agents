import Mathlib

/-!
# Zariski cancellation for affine three-space over the complex numbers

Source: https://arxiv.org/abs/2208.14736
Credit: @tushargupta-hy
-/

namespace OMA.S_zariski_cancellation_affine_three_space

theorem main : ∀ (A : Type*) [CommRing A] [Algebra ℂ A],
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) := by
  sorry

end OMA.S_zariski_cancellation_affine_three_space
