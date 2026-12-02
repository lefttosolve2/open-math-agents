import Mathlib

/-!
# (a+b)^4 ≥ 8ab(a²+b²) for a, b ≥ 0

The question asks to prove `(a+b)^4 ≥ 8ab(a²+b²)` for `a, b ≥ 0`.
Formalized here for real `a b`.

Source: https://math.stackexchange.com/questions/1653844
-/

namespace OMA.S_mse_1653844

theorem main : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 4 ≥ 8 * a * b * (a ^ 2 + b ^ 2) := by
  sorry

end OMA.S_mse_1653844
