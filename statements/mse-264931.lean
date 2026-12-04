import Mathlib

/-!
# a²/(a+b) + b²/(b+c) + c²/(c+a) ≥ (a+b+c)/2

The question asks to prove `a^2/(a+b) + b^2/(b+c) + c^2/(c+a) ≥ (1/2)(a+b+c)` for positive `a, b, c`.
Formalized here over the reals.

Source: https://math.stackexchange.com/questions/264931
-/

namespace OMA.S_mse_264931

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ^ 2 / (a + b) + b ^ 2 / (b + c) + c ^ 2 / (c + a) ≥ 1 / 2 * (a + b + c) := by
  sorry

end OMA.S_mse_264931
