import Mathlib

/-!
# MathOverflow mo-371719: Zariski cancellation problem over ℚ

Source: https://mathoverflow.net/questions/371719
-- Credit: @max-otc

Claim: if `ℚ[t_1, …, t_n] ≅ A[x_1, …, x_{n-1}]` (as ℚ-algebras), then `A ≅ ℚ[t]`.
The question asks whether this has been proven.

Conventions: `A` is a commutative ℚ-algebra, and `n ≥ 1` so that `n - 1` variables make sense.
Isomorphisms are ℚ-algebra isomorphisms. `ℚ[t_1, …, t_n]` is `MvPolynomial (Fin n) ℚ`,
`A[x_1, …, x_{n-1}]` is `MvPolynomial (Fin (n - 1)) A`, and `ℚ[t]` is `Polynomial ℚ`.
-/

namespace OMA.S_mo_371719

theorem main : ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℚ A], 1 ≤ n →
    Nonempty (MvPolynomial (Fin n) ℚ ≃ₐ[ℚ] MvPolynomial (Fin (n - 1)) A) →
    Nonempty (A ≃ₐ[ℚ] Polynomial ℚ) := by
  sorry

end OMA.S_mo_371719
