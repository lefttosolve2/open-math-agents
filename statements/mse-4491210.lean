import Mathlib

/-!
# a + b + c = 1 ⟹ (1 + a)(1 + b)(1 + c) ≥ 8(1 − a)(1 − b)(1 − c)

The question asks: `a, b, c ∈ ℝ⁺` with `a + b + c = 1`; prove that `(1 + a)(1 + b)(1 + c) ≥ 8(1 − a)(1 − b)(1 − c)`.

Source: https://math.stackexchange.com/questions/4491210
-/

namespace OMA.S_mse_4491210

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 → (1 + a) * (1 + b) * (1 + c) ≥ 8 * (1 - a) * (1 - b) * (1 - c) := by
  sorry

end OMA.S_mse_4491210
