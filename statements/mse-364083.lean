import Mathlib

/-!
# If D is an integral domain then D[x] is an integral domain

The question asks to prove that `D[x]` is an integral domain if `D` is one.
Formalized here for a commutative ring `D`.

Source: https://math.stackexchange.com/questions/364083
-/

namespace OMA.S_mse_364083

theorem main : ∀ (D : Type) [CommRing D] [IsDomain D], IsDomain (Polynomial D) := by
  sorry

end OMA.S_mse_364083
