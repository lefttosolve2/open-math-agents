import Mathlib

/-!
# a² + b² + c² + 2abc + 1 ≥ 2(ab + bc + ca) for a, b, c > 0

The question: is `a² + b² + c² + 2abc + 1 ≥ 2(ab + bc + ca)` true for all `a, b, c > 0`, or is there a counterexample? Answer: it is true.

Source: https://math.stackexchange.com/questions/544218
-/

namespace OMA.S_mse_544218

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 2 * (a * b + b * c + c * a) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 2 * a * b * c + 1 := by
  sorry

end OMA.S_mse_544218
