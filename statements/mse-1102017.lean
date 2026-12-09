import Mathlib

/-!
# If a² + b² = c² in integers then abc is even

The question asks: let `a`, `b`, and `c` be integers satisfying `a² + b² = c²`; prove that `abc` must be even.

Source: https://math.stackexchange.com/questions/1102017
-/

namespace OMA.S_mse_1102017

theorem main : ∀ a b c : ℤ, a ^ 2 + b ^ 2 = c ^ 2 → Even (a * b * c) := by
  sorry

end OMA.S_mse_1102017
