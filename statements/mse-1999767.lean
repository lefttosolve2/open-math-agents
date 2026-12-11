import Mathlib

/-!
# ∛(26 + 15√3) + ∛(26 − 15√3) = 4

The question: show that `∛(26 + 15√3) + ∛(26 − 15√3)` is an integer. It equals `4`: `(2 ± √3)³ = 26 ± 15√3` and `2 − √3 > 0`, so the cube roots are `2 + √3` and `2 − √3`. Both radicands are positive, so the real cube root is `x ^ (1/3)`.

Source: https://math.stackexchange.com/questions/1999767
-/

namespace OMA.S_mse_1999767

theorem main : (26 + 15 * Real.sqrt 3) ^ ((1 : ℝ) / 3) + (26 - 15 * Real.sqrt 3) ^ ((1 : ℝ) / 3) = 4 := by
  sorry

end OMA.S_mse_1999767
