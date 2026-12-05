import Mathlib

/-!
# max{(1-x)(1-y), xy, x(1-y)+y(1-x)} ≥ 4/9 on [0,1]²

The question: for `x, y ∈ [0, 1]`, show `max{(1-x)(1-y), xy, x(1-y) + y(1-x)} ≥ 4/9`.

Source: https://math.stackexchange.com/questions/2893478
-/

namespace OMA.S_mse_2893478

theorem main : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 4 / 9 ≤ max ((1 - x) * (1 - y)) (max (x * y) (x * (1 - y) + y * (1 - x))) := by
  sorry

end OMA.S_mse_2893478
