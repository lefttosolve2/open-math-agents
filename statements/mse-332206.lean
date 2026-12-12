import Mathlib

/-!
# A subring of an integral domain is an integral domain

The question asks for a proof that a subring `S` of an integral domain `R` is an integral domain.
Formalized here: that statement for subrings of a commutative ring.

Source: https://math.stackexchange.com/questions/332206
-/

namespace OMA.S_mse_332206

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] (S : Subring R), IsDomain S := by
  sorry

end OMA.S_mse_332206
