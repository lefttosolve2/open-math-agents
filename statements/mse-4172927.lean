import Mathlib

/-!
# 12 divides (a^2 - b^2)(a^2 - c^2)(b^2 - c^2)

The question asks: for natural numbers `a > b > c`, show that `(a^2-b^2)(a^2-c^2)(b^2-c^2)` is divisible by `12`.
Formalized here for natural `a > b > c`, with the product computed in `ℤ`.

Source: https://math.stackexchange.com/questions/4172927
-/

namespace OMA.S_mse_4172927

theorem main : ∀ a b c : ℕ, c < b → b < a → (12 : ℤ) ∣ ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) * ((a : ℤ) ^ 2 - (c : ℤ) ^ 2) * ((b : ℤ) ^ 2 - (c : ℤ) ^ 2) := by
  sorry

end OMA.S_mse_4172927
