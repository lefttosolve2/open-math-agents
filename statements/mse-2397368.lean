import Mathlib

/-!
# (x + 1)^x ≤ x^{x+1} for every natural number x > 2

The question: prove `(x + 1)^x ≤ x^{x+1}` for all `x > 2`; the question is about natural numbers (it fails at `x = 1, 2`, and for real `x` slightly above 2). Over `ℝ`, `1 + 1/x ≤ e^{1/x}` gives `(x + 1)^x ≤ e·x^x`, and `e < 3 ≤ x`.

Source: https://math.stackexchange.com/questions/2397368
-/

namespace OMA.S_mse_2397368

theorem main : ∀ x : ℕ, 2 < x → (x + 1) ^ x ≤ x ^ (x + 1) := by
  sorry

end OMA.S_mse_2397368
