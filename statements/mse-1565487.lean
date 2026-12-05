import Mathlib

/-!
# The solutions of x^8 ≡ 3 (mod 13) are x ≡ 4, 6, 7, 9

The question asks for all incongruent solutions of `x^8 ≡ 3 (mod 13)`. The answer: `x ≡ 4, 6, 7, 9 (mod 13)`.

Source: https://math.stackexchange.com/questions/1565487
-/

namespace OMA.S_mse_1565487

theorem main : ∀ x : ℤ, x ^ 8 ≡ 3 [ZMOD 13] ↔ x % 13 = 4 ∨ x % 13 = 6 ∨ x % 13 = 7 ∨ x % 13 = 9 := by
  sorry

end OMA.S_mse_1565487
