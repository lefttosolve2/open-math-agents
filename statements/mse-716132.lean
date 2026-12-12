import Mathlib

/-!
# (a + b)^n ≡ a^n + b^n (mod 2) for n > 0

The question asks to show that for all integers `a, b` and every `n > 0`, `(a + b)^n ≡ a^n + b^n (mod 2)`.

Source: https://math.stackexchange.com/questions/716132
-/

namespace OMA.S_mse_716132

theorem main : ∀ a b : ℤ, ∀ n : ℕ, 0 < n → (a + b) ^ n ≡ a ^ n + b ^ n [ZMOD 2] := by
  sorry

end OMA.S_mse_716132
