import Mathlib

/-!
# If a³ + b³ is even then a + b is even

The question asks to prove (indirectly) that for all integers `a, b`, if `a^3 + b^3` is even, then `a + b` is even.
Formalized here over the integers.

Source: https://math.stackexchange.com/questions/4668507
-/

namespace OMA.S_mse_4668507

theorem main : ∀ a b : ℤ, Even (a ^ 3 + b ^ 3) → Even (a + b) := by
  sorry

end OMA.S_mse_4668507
