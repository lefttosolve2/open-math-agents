import Mathlib

/-!
# b(1 − a²) = a(1 − b²) holds exactly when a = b or ab = −1

The question: if `b(1 − a²) = a(1 − b²)`, show that `a = b` or `(a, b) = (1, −1)` or `(−1, 1)` are the only real solutions, or give a counterexample. The claim is false: `b(1 − a²) − a(1 − b²) = (b − a)(1 + ab)`, so the solutions are exactly `a = b` or `ab = −1` (for example `a = 2`, `b = −1/2`). Stated as this characterization.

Source: https://math.stackexchange.com/questions/754575
-/

namespace OMA.S_mse_754575

theorem main : ∀ a b : ℝ, b * (1 - a ^ 2) = a * (1 - b ^ 2) ↔ (a = b ∨ a * b = -1) := by
  sorry

end OMA.S_mse_754575
