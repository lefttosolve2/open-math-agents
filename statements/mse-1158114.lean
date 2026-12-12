import Mathlib

/-!
# Among a, b, a + b, a - b one is divisible by 3

The question asks for a proof that for positive integers `a, b > 1`, one of `a`, `b`, `a + b`, `a − b`
is divisible by `3`.
Formalized here: for integers `a, b > 1`, that statement.

Source: https://math.stackexchange.com/questions/1158114
-/

namespace OMA.S_mse_1158114

theorem main : ∀ a b : ℤ, 1 < a → 1 < b → (3 : ℤ) ∣ a ∨ (3 : ℤ) ∣ b ∨ (3 : ℤ) ∣ a + b ∨ (3 : ℤ) ∣ a - b := by
  sorry

end OMA.S_mse_1158114
