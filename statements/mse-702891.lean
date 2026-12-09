import Mathlib

/-!
# a + b + c ≥ abc ⟹ a² + b² + c² ≥ √3·abc

The question asks: `a, b, c` are positive real numbers such that `a + b + c ≥ abc`; prove that `a² + b² + c² ≥ √3·abc`.

Source: https://math.stackexchange.com/questions/702891
-/

namespace OMA.S_mse_702891

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c ≥ a * b * c → a ^ 2 + b ^ 2 + c ^ 2 ≥ Real.sqrt 3 * (a * b * c) := by
  sorry

end OMA.S_mse_702891
