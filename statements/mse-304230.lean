import Mathlib

/-!
# Positive integers with 2/x + 3/y = 1

The question asks to find all pairs of positive whole numbers `x`, `y` with `2/x + 3/y = 1`.
Formalized here with the answer: `(x, y)` is one of `(3, 9)`, `(4, 6)`, `(5, 5)`, `(8, 4)`.

Source: https://math.stackexchange.com/questions/304230
-/

namespace OMA.S_mse_304230

theorem main : ∀ x y : ℕ, 0 < x → 0 < y → ((2 : ℚ) / x + 3 / y = 1 ↔ (x = 3 ∧ y = 9) ∨ (x = 4 ∧ y = 6) ∨ (x = 5 ∧ y = 5) ∨ (x = 8 ∧ y = 4)) := by
  sorry

end OMA.S_mse_304230
