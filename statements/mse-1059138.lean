import Mathlib

/-!
# The roots of x⁴ − 2(a + b)x² + (a − b)² are ±√a ± √b

The question: prove the roots of `x⁴ − 2(a + b)x² + (a − b)² = 0` are `√a + √b`, `√a − √b`, `−√a + √b`, `−√a − √b`, without substituting four times. Stated for `a, b ≥ 0` (the real square roots), as an "if and only if". The quartic factors as `((x − √a)² − b)((x + √a)² − b)`, the product of the four linear factors.

Source: https://math.stackexchange.com/questions/1059138
-/

namespace OMA.S_mse_1059138

theorem main : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ x : ℝ, (x ^ 4 - 2 * (a + b) * x ^ 2 + (a - b) ^ 2 = 0 ↔ x = Real.sqrt a + Real.sqrt b ∨ x = Real.sqrt a - Real.sqrt b ∨ x = -Real.sqrt a + Real.sqrt b ∨ x = -Real.sqrt a - Real.sqrt b) := by
  sorry

end OMA.S_mse_1059138
