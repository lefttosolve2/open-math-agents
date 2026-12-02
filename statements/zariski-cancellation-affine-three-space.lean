import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.MvPolynomial.CommRing

namespace OMA.S_zariski_cancellation_affine_three_space

universe u

/-- Zariski cancellation for affine three-space over the complex numbers.
See https://lefttosolve.com/p/zariski-cancellation-affine-three-space
and https://arxiv.org/abs/2208.14736. -/
theorem main :
    ∀ (A : Type u) [CommRing A] [Algebra ℂ A],
      Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
        Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) := by
  sorry

end OMA.S_zariski_cancellation_affine_three_space
