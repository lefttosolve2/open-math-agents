import Mathlib

/-!
# x ∗ y = (x + y)/(1 + xy) is a closed operation on (−1, 1)

The question: prove that `x ∗ y = (x + y)/(1 + xy)` is a stable part (closed operation) on `G = (−1, 1)`. For `x, y ∈ (−1, 1)`, `1 + xy > 0`, and `−(1 + xy) < x + y < 1 + xy` because `(1 + x)(1 + y) > 0` and `(1 − x)(1 − y) > 0`.

Source: https://math.stackexchange.com/questions/1328260
-/

namespace OMA.S_mse_1328260

theorem main : ∀ x y : ℝ, x ∈ Set.Ioo (-1) 1 → y ∈ Set.Ioo (-1) 1 → (x + y) / (1 + x * y) ∈ Set.Ioo (-1) 1 := by
  sorry

end OMA.S_mse_1328260
