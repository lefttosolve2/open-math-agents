import Mathlib

/-!
# If R is an integral domain then R[x] is an integral domain

The question asks for a proof that if a commutative ring `R` is an integral domain then `R[x]` is also an integral domain.
Formalized here: for a commutative ring `R` with `IsDomain R`, `IsDomain (Polynomial R)`.

Source: https://math.stackexchange.com/questions/2187381
-/

namespace OMA.S_mse_2187381

theorem main : ∀ (R : Type) [CommRing R], IsDomain R → IsDomain (Polynomial R) := by
  sorry

end OMA.S_mse_2187381
