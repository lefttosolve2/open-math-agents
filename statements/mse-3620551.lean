import Mathlib

/-!
# For triangle sides with a + b + c = 1: a³ + b³ + c³ + 3abc < 1/4

The question asks: let `a`, `b`, `c` be side lengths of a triangle such that `a + b + c = 1`; prove that `a³ + b³ + c³ + 3abc < 1/4`.
Formalized here for positive reals satisfying the three strict triangle inequalities.

Source: https://math.stackexchange.com/questions/3620551
-/

namespace OMA.S_mse_3620551

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a < b + c → b < a + c → c < a + b → a + b + c = 1 → a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c < 1 / 4 := by
  sorry

end OMA.S_mse_3620551
