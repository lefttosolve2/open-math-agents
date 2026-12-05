import Mathlib

/-!
# a ⋆ b = ab + a + b is a binary operation on ℚ ∖ {−1}

The question: show that `a ⋆ b = ab + a + b` is a binary operation on `ℚ ∖ {−1}` (as part of showing it is a group). Stated as closure: `a, b ≠ −1` implies `ab + a + b ≠ −1`. Indeed `ab + a + b + 1 = (a + 1)(b + 1) ≠ 0`.

Source: https://math.stackexchange.com/questions/980196
-/

namespace OMA.S_mse_980196

theorem main : ∀ a b : ℚ, a ≠ -1 → b ≠ -1 → a * b + a + b ≠ -1 := by
  sorry

end OMA.S_mse_980196
