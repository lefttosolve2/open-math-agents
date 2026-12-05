import Mathlib

/-!
# (a + c)(a + b + c) < 0 implies (b - c)² > 4a(a + b + c)

The question: for real `a, b, c`, if `(a + c)(a + b + c) < 0`, prove `(b - c)² > 4a(a + b + c)`.

Source: https://math.stackexchange.com/questions/128898
-/

namespace OMA.S_mse_128898

theorem main : ∀ a b c : ℝ, (a + c) * (a + b + c) < 0 → 4 * a * (a + b + c) < (b - c) ^ 2 := by
  sorry

end OMA.S_mse_128898
