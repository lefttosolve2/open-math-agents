import Mathlib

/-!
# a^n divides b^n if and only if a divides b

The question asks for a proof that for positive integers `a, b, n`, `a^n` divides `b^n` if and only if `a` divides `b`.
Formalized here: for natural numbers `a, b` and `n > 0`, `a ^ n ∣ b ^ n ↔ a ∣ b`.

Source: https://math.stackexchange.com/questions/571115
-/

namespace OMA.S_mse_571115

theorem main : ∀ a b n : ℕ, 0 < n → (a ^ n ∣ b ^ n ↔ a ∣ b) := by
  sorry

end OMA.S_mse_571115
