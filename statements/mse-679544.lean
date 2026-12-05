import Mathlib

/-!
# a + b + c ≤ a³/(bc) + b³/(ca) + c³/(ab) for positive reals

The question asks to prove `a + b + c ≤ a³/(bc) + b³/(ca) + c³/(ab)` for positive real numbers `a, b, c`.

Source: https://math.stackexchange.com/questions/679544
-/

namespace OMA.S_mse_679544

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c ≤ a ^ 3 / (b * c) + b ^ 3 / (c * a) + c ^ 3 / (a * b) := by
  sorry

end OMA.S_mse_679544
