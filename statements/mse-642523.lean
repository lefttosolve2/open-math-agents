import Mathlib

/-!
# (a^3 + 2b + 2/(a^2+1))(b^3 + 2c + 2/(b^2+1))(c^3 + 2a + 2/(c^2+1)) >= 64 when abc >= 1

The question asks to prove that for positive reals `a, b, c` with `abc ≥ 1`, `(a^3 + 2b + 2/(a^2+1))(b^3 + 2c + 2/(b^2+1))(c^3 + 2a + 2/(c^2+1)) ≥ 64`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/642523
-/

namespace OMA.S_mse_642523

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 1 ≤ a * b * c → 64 ≤ (a ^ 3 + 2 * b + 2 / (a ^ 2 + 1)) * (b ^ 3 + 2 * c + 2 / (b ^ 2 + 1)) * (c ^ 3 + 2 * a + 2 / (c ^ 2 + 1)) := by
  sorry

end OMA.S_mse_642523
