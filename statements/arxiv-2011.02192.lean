import Mathlib

/-!
# Quadratic factor over the reduced spectral curve

Johannes Horn, *sl(2)-type singular fibres of the symplectic and odd orthogonal
Hitchin system*, the polynomial factorization in the proof of Proposition 2.14.
https://arxiv.org/abs/2011.02192

Write P for the reduced characteristic polynomial in the squared spectral
coordinate. On the reduced spectral curve, the induced coefficient b₂ is the
negative of a root of P. The pullback of the characteristic polynomial,
obtained by substituting the square of the spectral variable into P, is
divisible by the quadratic polynomial with constant coefficient b₂.
-/

namespace OMA.S_arxiv_2011_02192

open Polynomial

theorem main :
    ∀ {A : Type*} [CommRing A] (P : A[X]) (b₂ : A), P.IsRoot (-b₂) →
      X ^ 2 + C b₂ ∣ expand A 2 P := by
  sorry

end OMA.S_arxiv_2011_02192
