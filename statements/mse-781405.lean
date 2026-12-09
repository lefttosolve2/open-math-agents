import Mathlib

/-!
# a²/(b+c) + b²/(a+c) + c²/(a+b) ≤ (a⁴+b⁴+c⁴)/(2abc)

The question: for real `a, b, c > 0`, prove `a²/(b+c) + b²/(a+c) + c²/(a+b) ≤ (a⁴ + b⁴ + c⁴)/(2abc)`.

Source: https://math.stackexchange.com/questions/781405
-/

namespace OMA.S_mse_781405

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ^ 2 / (b + c) + b ^ 2 / (a + c) + c ^ 2 / (a + b) ≤ (a ^ 4 + b ^ 4 + c ^ 4) / (2 * a * b * c) := by
  sorry

end OMA.S_mse_781405
