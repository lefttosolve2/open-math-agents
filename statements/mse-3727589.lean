import Mathlib

/-!
# All positive x with 29x^33 ≡ 27 mod 11

The question asks to find all positive integers `x` that satisfy `29x^33 ≡ 27 (mod 11)`. The answer is `x ≡ 6 (mod 11)`.

Source: https://math.stackexchange.com/questions/3727589
-/

namespace OMA.S_mse_3727589

theorem main : ∀ x : ℕ, 0 < x → (29 * x ^ 33 ≡ 27 [MOD 11] ↔ x % 11 = 6) := by
  sorry

end OMA.S_mse_3727589
