import Mathlib

/-!
# Proper finitely generated bounds on pointwise polynomial membership

MathOverflow question 282156 and Mark Spivakovsky's answer.
https://mathoverflow.net/questions/282156

The map from the chosen stage to the limit determines the evaluation
ideals. A proper finitely generated bound for all polynomials satisfying
the pointwise condition exists exactly when some evaluation ideal is proper.
The equivalence holds for any algebra homomorphism from the chosen stage.
-/

namespace OMA.S_mo_282156

open Polynomial

def evaluationIdeal {K A₀ A : Type*} [Field K] [CommRing A₀] [CommRing A]
    [Algebra K A₀] [Algebra K A] {n : ℕ}
    (φ : A₀ →ₐ[K] A) (f : Fin n → A₀[X]) (k : K) : Ideal A :=
  Ideal.span (Set.range (fun i => φ ((f i).eval (algebraMap K A₀ k))))

theorem main : ∀ (K A₀ A : Type) [Field K] [CommRing A₀] [CommRing A]
    [Algebra K A₀] [Algebra K A] (n : ℕ)
    (φ : A₀ →ₐ[K] A) (f : Fin n → A₀[X]),
    (∃ I : Ideal A[X], I ≠ ⊤ ∧ I.FG ∧
      ∀ F : A[X], (∀ k : K, F.eval (algebraMap K A k) ∈ evaluationIdeal φ f k) → F ∈ I)
      ↔ ∃ k : K, evaluationIdeal φ f k ≠ ⊤ := by
  sorry

end OMA.S_mo_282156
