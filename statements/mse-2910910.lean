import Mathlib

/-!
# 9(a^3 + b^3 + c^3) ≥ (a + b + c)^3

The question asks to prove that for `a, b, c ∈ (0, ∞)`, `9(a^3 + b^3 + c^3) ≥ (a + b + c)^3`.

Source: https://math.stackexchange.com/questions/2910910
-/

namespace OMA.S_mse_2910910

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 9 * (a ^ 3 + b ^ 3 + c ^ 3) ≥ (a + b + c) ^ 3 := by
  sorry

end OMA.S_mse_2910910
