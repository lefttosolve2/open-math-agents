import Mathlib

/-!
# x³ + y³ ≥ (x + y)³/4 for positive x, y

The question asks to prove `x³ + y³ ≥ (1/4)(x + y)³` for all positive `x`, `y`.
Formalized here for positive reals.

Source: https://math.stackexchange.com/questions/1856948
-/

namespace OMA.S_mse_1856948

theorem main : ∀ x y : ℝ, 0 < x → 0 < y → x ^ 3 + y ^ 3 ≥ (x + y) ^ 3 / 4 := by
  sorry

end OMA.S_mse_1856948
