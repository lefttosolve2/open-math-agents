import Mathlib

/-!
# If a is a root of x³ − 21x + 35, so is a² + 2a − 14

The question: let `a` be a root of the cubic `x³ − 21x + 35 = 0`; prove that `a² + 2a − 14` is also a root. Stated for real `a`. With `b = a² + 2a − 14`, `b³ − 21b + 35 = (a³ + 6a² − 9a − 69)(a³ − 21a + 35)`.

Source: https://math.stackexchange.com/questions/1638609
-/

namespace OMA.S_mse_1638609

theorem main : ∀ a : ℝ, a ^ 3 - 21 * a + 35 = 0 → (a ^ 2 + 2 * a - 14) ^ 3 - 21 * (a ^ 2 + 2 * a - 14) + 35 = 0 := by
  sorry

end OMA.S_mse_1638609
