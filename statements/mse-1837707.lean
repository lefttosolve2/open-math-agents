import Mathlib

/-!
# x is odd if and only if 3x + 6 is odd

The question asks for a proof that an integer `x` is odd if and only if `3x + 6` is odd.
Formalized here: for every integer `x`, `Odd x ↔ Odd (3 * x + 6)`.

Source: https://math.stackexchange.com/questions/1837707
-/

namespace OMA.S_mse_1837707

theorem main : ∀ x : ℤ, Odd x ↔ Odd (3 * x + 6) := by
  sorry

end OMA.S_mse_1837707
