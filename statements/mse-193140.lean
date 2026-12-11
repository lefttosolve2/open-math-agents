import Mathlib

/-!
# a + b + c = 3, a, b, c ≥ 0 implies a² + b² + c² + ab + bc + ca ≥ 6

The question: for non-negative reals `a, b, c` with `a + b + c = 3`, prove `a² + b² + c² + ab + bc + ca ≥ 6`.

Source: https://math.stackexchange.com/questions/193140
-/

namespace OMA.S_mse_193140

theorem main : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 3 → 6 ≤ a ^ 2 + b ^ 2 + c ^ 2 + a * b + b * c + c * a := by
  sorry

end OMA.S_mse_193140
