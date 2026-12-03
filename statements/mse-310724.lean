import Mathlib

/-!
# X = (X + Y) Z with X, Y, Z invertible implies X + Y invertible

The question asks for a proof that if `X, Y, Z` are invertible matrices and `X = (X + Y) Z` then
`X + Y` is invertible.
Formalized here: that statement for square matrices over a commutative ring; `Y` is not assumed invertible
since the conclusion does not need it.

Source: https://math.stackexchange.com/questions/310724
-/

namespace OMA.S_mse_310724

theorem main : ∀ (n : Type) [Fintype n] [DecidableEq n] (R : Type) [CommRing R] (X Y Z : Matrix n n R),
    IsUnit X → IsUnit Z → X = (X + Y) * Z → IsUnit (X + Y) := by
  sorry

end OMA.S_mse_310724
