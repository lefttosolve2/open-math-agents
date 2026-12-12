import Mathlib

/-!
# a + b divides a^n + b^n for odd n

The question asks for a proof that `a^n + b^n` is divisible by `a + b` when `n` is odd.
Formalized here: for integers `a, b` and odd natural `n`, `a + b ∣ a ^ n + b ^ n`.

Source: https://math.stackexchange.com/questions/641443
-/

namespace OMA.S_mse_641443

theorem main : ∀ (a b : ℤ) (n : ℕ), Odd n → a + b ∣ a ^ n + b ^ n := by
  sorry

end OMA.S_mse_641443
