import Mathlib

/-!
# Positive integers with 2x + 7y dividing 7x + 2y

The question asks for all positive integers `x, y` such that `2x + 7y` divides `7x + 2y`.
Formalized here: for positive natural numbers `x, y`, `2 * x + 7 * y ∣ 7 * x + 2 * y` iff `x = y ∨ x = 4 * y ∨ x = 19 * y`.

Source: https://math.stackexchange.com/questions/1280758
-/

namespace OMA.S_mse_1280758

theorem main : ∀ x y : ℕ, 0 < x → 0 < y → ((2 * x + 7 * y ∣ 7 * x + 2 * y) ↔ (x = y ∨ x = 4 * y ∨ x = 19 * y)) := by
  sorry

end OMA.S_mse_1280758
