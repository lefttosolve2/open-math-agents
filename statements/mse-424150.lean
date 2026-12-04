import Mathlib

/-!
# Σ (b^2+c^2)/(b+c) ≥ a + b + c

The question asks to show `(b²+c²)/(b+c) + (c²+a²)/(c+a) + (a²+b²)/(a+b) ≥ a + b + c` for positive `a, b, c`.
Formalized for positive reals.

Source: https://math.stackexchange.com/questions/424150
-/

namespace OMA.S_mse_424150

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c ≤ (b ^ 2 + c ^ 2) / (b + c) + (c ^ 2 + a ^ 2) / (c + a) + (a ^ 2 + b ^ 2) / (a + b) := by
  sorry

end OMA.S_mse_424150
