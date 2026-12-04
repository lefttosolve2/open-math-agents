import Mathlib

/-!
# a⁴ + 2a³b + 2ab³ + b⁴ ≥ 6a²b² for positive a, b

The question asks to prove that for any positive real numbers `a` and `b`, `a⁴ + 2a³b + 2ab³ + b⁴ ≥ 6a²b²`.
Formalized here as stated.

Source: https://math.stackexchange.com/questions/3735042
-/

namespace OMA.S_mse_3735042

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → a ^ 4 + 2 * a ^ 3 * b + 2 * a * b ^ 3 + b ^ 4 ≥ 6 * a ^ 2 * b ^ 2 := by
  sorry

end OMA.S_mse_3735042
