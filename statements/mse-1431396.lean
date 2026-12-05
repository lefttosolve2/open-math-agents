import Mathlib

/-!
# An integer that is both a square and a cube is 0, 1, 9 or 28 mod 36

The question (Burton 4.2.10(e)) asks to prove that if an integer `a` is both a square and a cube, then `a ≡ 0, 1, 9` or `28 (mod 36)`.

Source: https://math.stackexchange.com/questions/1431396
-/

namespace OMA.S_mse_1431396

theorem main : ∀ a : ℤ, (∃ x : ℤ, a = x ^ 2) → (∃ y : ℤ, a = y ^ 3) → a % 36 = 0 ∨ a % 36 = 1 ∨ a % 36 = 9 ∨ a % 36 = 28 := by
  sorry

end OMA.S_mse_1431396
