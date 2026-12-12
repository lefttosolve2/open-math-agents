import Mathlib

/-!
# The integers x with x/(x-1) an integer are 0 and 2

The question asks for all integers `x` such that `x/(x-1)` is an integer; it finds `0` and `2`.
Formalized here: for an integer `x`, `x - 1` divides `x` iff `x = 0` or `x = 2`.

Source: https://math.stackexchange.com/questions/2693328
-/

namespace OMA.S_mse_2693328

theorem main : ∀ x : ℤ, (x - 1) ∣ x ↔ (x = 0 ∨ x = 2) := by
  sorry

end OMA.S_mse_2693328
