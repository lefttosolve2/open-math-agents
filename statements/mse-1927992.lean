import Mathlib

/-!
# ab/c + ac/b + bc/a ≥ a² + b² + c² - abc + 1 on [10, 100]

The question asks: let `a, b, c ∈ [10, 100]`. Prove `ab/c + ac/b + bc/a ≥ a^2 + b^2 + c^2 - abc + 1`.
Formalized here over the reals.

Source: https://math.stackexchange.com/questions/1927992
-/

namespace OMA.S_mse_1927992

theorem main : ∀ a b c : ℝ, 10 ≤ a → a ≤ 100 → 10 ≤ b → b ≤ 100 → 10 ≤ c → c ≤ 100 → a * b / c + a * c / b + b * c / a ≥ a ^ 2 + b ^ 2 + c ^ 2 - a * b * c + 1 := by
  sorry

end OMA.S_mse_1927992
