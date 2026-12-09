import Mathlib

/-!
# a, b, c ∈ [0, 1), a + b + c = 2 ⟹ a³ + b³ + c³ + 2abc ≤ 2

The question asks: let `a, b, c ∈ [0, 1)` with `a + b + c = 2`; prove that `a³ + b³ + c³ + 2abc ≤ 2`.

Source: https://math.stackexchange.com/questions/4468568
-/

namespace OMA.S_mse_4468568

theorem main : ∀ a b c : ℝ, 0 ≤ a → a < 1 → 0 ≤ b → b < 1 → 0 ≤ c → c < 1 → a + b + c = 2 → a ^ 3 + b ^ 3 + c ^ 3 + 2 * a * b * c ≤ 2 := by
  sorry

end OMA.S_mse_4468568
