import Mathlib

/-!
# a > b > c > 0 ⟹ a³b + b³c + c³a > a²b² + b²c² + a²c²

The question asks to prove `a³b + b³c + c³a > a²b² + b²c² + a²c²` given `a > b > c > 0`.
Formalized here for real `a`, `b`, `c`.

Source: https://math.stackexchange.com/questions/4608532
-/

namespace OMA.S_mse_4608532

theorem main : ∀ a b c : ℝ, 0 < c → c < b → b < a → a ^ 3 * b + b ^ 3 * c + c ^ 3 * a > a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + a ^ 2 * c ^ 2 := by
  sorry

end OMA.S_mse_4608532
