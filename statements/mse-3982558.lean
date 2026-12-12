import Mathlib

/-!
# x <= y iff x <= (ax + by)/(a + b) <= y for a, b > 0

The question asks to prove that for real `x, y` and `a, b > 0`, `x ≤ y` holds if and only if `x ≤ (ax + by)/(a + b) ≤ y`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/3982558
-/

namespace OMA.S_mse_3982558

theorem main : ∀ x y a b : ℝ, 0 < a → 0 < b → (x ≤ y ↔ x ≤ (a * x + b * y) / (a + b) ∧ (a * x + b * y) / (a + b) ≤ y) := by
  sorry

end OMA.S_mse_3982558
