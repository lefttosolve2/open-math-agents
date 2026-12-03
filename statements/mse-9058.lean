import Mathlib

/-!
# Values of a and b from x² - ax + 144 = (x - b)²

The question asks for `a` and `b` from the identity `x² - ax + 144 = (x - b)²`.
Formalized here: `(b, a) = (12, 24)` or `(-12, -24)`.

Source: https://math.stackexchange.com/questions/9058
-/

namespace OMA.S_mse_9058

theorem main : ∀ a b : ℝ, (∀ x : ℝ, x ^ 2 - a * x + 144 = (x - b) ^ 2) → (b = 12 ∧ a = 24) ∨ (b = -12 ∧ a = -24) := by
  sorry

end OMA.S_mse_9058
