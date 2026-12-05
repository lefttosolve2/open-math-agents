import Mathlib

/-!
# a^2/b^2 + b^2/c^2 + c^2/a^2 >= a/b + b/c + c/a for positive a, b, c

The question asks to prove that for `a, b, c > 0`, `a²/b² + b²/c² + c²/a² ≥ a/b + b/c + c/a`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/3446925
-/

namespace OMA.S_mse_3446925

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a / b + b / c + c / a ≤ a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 := by
  sorry

end OMA.S_mse_3446925
