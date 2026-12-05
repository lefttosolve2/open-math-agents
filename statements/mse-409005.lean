import Mathlib

/-!
# The positive integers x with 13 | x^2 + 1 are those with x ≡ 5 or 8 (mod 13)

The question asks for all positive integers `x` such that `13 ∣ x^2 + 1`. The answer: exactly those with `x ≡ 5` or `x ≡ 8 (mod 13)`.

Source: https://math.stackexchange.com/questions/409005
-/

namespace OMA.S_mse_409005

theorem main : ∀ x : ℕ, 0 < x → (13 ∣ x ^ 2 + 1 ↔ x % 13 = 5 ∨ x % 13 = 8) := by
  sorry

end OMA.S_mse_409005
