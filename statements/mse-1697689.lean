import Mathlib

/-!
# a² = b² + c² with a, b, c > 0 implies aⁿ > bⁿ + cⁿ for n > 2

The question: `a, b, c` are positive with `a² = b² + c²`; show `aⁿ > bⁿ + cⁿ` for `n > 2`. Formalized for natural `n`.

Source: https://math.stackexchange.com/questions/1697689
-/

namespace OMA.S_mse_1697689

theorem main : ∀ a b c : ℝ, ∀ n : ℕ, 0 < a → 0 < b → 0 < c → a ^ 2 = b ^ 2 + c ^ 2 → 2 < n → b ^ n + c ^ n < a ^ n := by
  sorry

end OMA.S_mse_1697689
