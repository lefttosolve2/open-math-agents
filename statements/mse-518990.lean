import Mathlib

/-!
# 0 < c ≤ b ≤ 1 ≤ a, a² + b² + c² = 3 implies a + b ≤ 1 + √2

The question: let `0 < c ≤ b ≤ 1 ≤ a` with `a² + b² + c² = 3`; show `a + b ≤ 1 + √2`.

Source: https://math.stackexchange.com/questions/518990
-/

namespace OMA.S_mse_518990

theorem main : ∀ a b c : ℝ, 0 < c → c ≤ b → b ≤ 1 → 1 ≤ a → a ^ 2 + b ^ 2 + c ^ 2 = 3 → a + b ≤ 1 + Real.sqrt 2 := by
  sorry

end OMA.S_mse_518990
