import Mathlib

/-!
# Weighted AM-GM: x^a y^b ≤ a x + b y

The question asks for a proof that `x^a y^b ≤ a x + b y` when `a, b ≥ 0`, `a + b = 1` and `x, y > 0`.
Formalized here: with real powers.

Source: https://math.stackexchange.com/questions/1223381
-/

namespace OMA.S_mse_1223381

theorem main : ∀ a b x y : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → 0 < x → 0 < y → x ^ a * y ^ b ≤ a * x + b * y := by
  sorry

end OMA.S_mse_1223381
