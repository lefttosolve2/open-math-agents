import Mathlib

/-!
# Integer solutions of 1/x + 1/y = 2/3

The question asks for all integer solutions `(x, y)` of `1/x + 1/y = 2/3`. The answer: `(2, 6), (6, 2), (3, 3), (1, -3), (-3, 1)`. Formalized for nonzero integers `x, y`, with the equation in `ℚ`.

Source: https://math.stackexchange.com/questions/1737570
-/

namespace OMA.S_mse_1737570

theorem main : ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → ((1 : ℚ) / x + 1 / y = 2 / 3 ↔ (x = 2 ∧ y = 6) ∨ (x = 6 ∧ y = 2) ∨ (x = 3 ∧ y = 3) ∨ (x = 1 ∧ y = -3) ∨ (x = -3 ∧ y = 1)) := by
  sorry

end OMA.S_mse_1737570
