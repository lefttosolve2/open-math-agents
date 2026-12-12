import Mathlib

/-!
# If a² + b² > a + b with a, b > 0 then a³ + b³ > a² + b²

The question asks: if `a, b > 0` and `a² + b² > a + b`, prove that `a³ + b³ > a² + b²`.
Formalized here for real `a`, `b`.

Source: https://math.stackexchange.com/questions/2934061
-/

namespace OMA.S_mse_2934061

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → a ^ 2 + b ^ 2 > a + b → a ^ 3 + b ^ 3 > a ^ 2 + b ^ 2 := by
  sorry

end OMA.S_mse_2934061
