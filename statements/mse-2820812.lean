import Mathlib

/-!
# A commutative ring with a subring that is a domain need not be a domain

The question: prove or disprove that if `R` is a commutative ring and its subring `R′` is a domain, then `R` is a domain. It is false. In `R = ℤ × ℤ` the smallest subring `{(n, n)}` is isomorphic to `ℤ` (the first projection is injective on it), so it is a domain, while `(1, 0)(0, 1) = 0` in `R`.

Source: https://math.stackexchange.com/questions/2820812
-/

namespace OMA.S_mse_2820812

theorem main : ¬ ∀ (R : Type) [CommRing R] (S : Subring R), IsDomain S → IsDomain R := by
  sorry

end OMA.S_mse_2820812
