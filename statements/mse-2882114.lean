import Mathlib

/-!
# α, β roots of x² + x - 1: V_n + V_{n-3} = 2 V_{n-2} for V_n = αⁿ + βⁿ

The question: `α, β` are roots of `x² + x - 1 = 0` and `V_n = αⁿ + βⁿ`; prove `V_n + V_{n-3} = 2 V_{n-2}`.
Formalized for `n ≥ 3` (so every index is a natural number) and for any two roots `α, β` of the equation.

Source: https://math.stackexchange.com/questions/2882114
-/

namespace OMA.S_mse_2882114

theorem main : ∀ α β : ℝ, α ^ 2 + α - 1 = 0 → β ^ 2 + β - 1 = 0 → ∀ n : ℕ, 3 ≤ n → (α ^ n + β ^ n) + (α ^ (n - 3) + β ^ (n - 3)) = 2 * (α ^ (n - 2) + β ^ (n - 2)) := by
  sorry

end OMA.S_mse_2882114
