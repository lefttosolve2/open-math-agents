import Mathlib

/-!
# n ≡ 3 or 6 mod 9 is not a sum of two squares

The question asks to show that if `n ≡ 3, 6 (mod 9)` then `n` is not a sum of two squares.
Formalized here: for integers, `n ≡ 3 [ZMOD 9] ∨ n ≡ 6 [ZMOD 9] → n ≠ a ^ 2 + b ^ 2`.

Source: https://math.stackexchange.com/questions/1794390
-/

namespace OMA.S_mse_1794390

theorem main : ∀ n a b : ℤ, (n ≡ 3 [ZMOD 9] ∨ n ≡ 6 [ZMOD 9]) → n ≠ a ^ 2 + b ^ 2 := by
  sorry

end OMA.S_mse_1794390
