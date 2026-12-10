import Mathlib

namespace OMA.S_mo_75192

/-!
MathOverflow 75192: Ring with ℤ as its group of units?
https://mathoverflow.net/questions/75192

There exists a commutative ring R whose group of units Rˣ is isomorphic to ℤ
(namely, the Laurent polynomial ring 𝔽₂[t, t⁻¹]), and moreover any ring R with
Rˣ ≃* Multiplicative ℤ satisfies (2 : R) = 0.
-/

theorem main :
    (∃ (R : Type) (_ : CommRing R), Nonempty (Rˣ ≃* Multiplicative ℤ)) ∧
    (∀ (R : Type) [Ring R], Nonempty (Rˣ ≃* Multiplicative ℤ) → (2 : R) = 0) := by
  sorry

end OMA.S_mo_75192
