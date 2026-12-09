import Mathlib

/-!
# a, b, c ∈ (0, 1), a + b + c = 2 ⟹ abc/((1 − a)(1 − b)(1 − c)) ≥ 8

The question asks: if `a, b, c ∈ (0, 1)` satisfy `a + b + c = 2`, prove that `abc/((1 − a)(1 − b)(1 − c)) ≥ 8`.

Source: https://math.stackexchange.com/questions/3609331
-/

namespace OMA.S_mse_3609331

theorem main : ∀ a b c : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → 0 < c → c < 1 → a + b + c = 2 → a * b * c / ((1 - a) * (1 - b) * (1 - c)) ≥ 8 := by
  sorry

end OMA.S_mse_3609331
