import Mathlib

/-!
# (a+b+c)^2/3 <= a^2 + b^2 + c^2 + 2(a - b + 1) for a, b, c > 1

The question asks to prove `(1/3)(a+b+c)^2 ≤ a^2 + b^2 + c^2 + 2(a - b + 1)` for real `a, b, c > 1`.
Formalized here exactly so (the proof does not use the lower bounds).

Source: https://math.stackexchange.com/questions/3076687
-/

namespace OMA.S_mse_3076687

theorem main : ∀ a b c : ℝ, 1 < a → 1 < b → 1 < c → (a + b + c) ^ 2 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a - b + 1) := by
  sorry

end OMA.S_mse_3076687
