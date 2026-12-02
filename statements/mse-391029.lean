import Mathlib

/-!
# Idempotents of a local ring

The question asks to show that in a commutative ring with unity and a unique maximal ideal the equation x^2 = x has only the two solutions 0 and 1.
Formalized here: in a commutative local ring the solutions of x^2 = x are exactly 0 and 1, and these are distinct.

Source: https://math.stackexchange.com/questions/391029
-/

namespace OMA.S_mse_391029

theorem main : ∀ (R : Type) [CommRing R] [IsLocalRing R],
    {x : R | x ^ 2 = x} = {0, 1} ∧ (0 : R) ≠ 1 := by
  sorry

end OMA.S_mse_391029
