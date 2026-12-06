import Mathlib

/-!
# a² < 2 and b = 2(a+1)/(a+2) imply b² < 2

The question: let `a² < 2` and `b = 2(a + 1)/(a + 2)`; show `b² < 2`. From `a² < 2`, `a > −2`, so `a + 2 > 0`, and `b² < 2` is equivalent to `4(a + 1)² < 2(a + 2)²`, that is `2a² < 4`.

Source: https://math.stackexchange.com/questions/2671699
-/

namespace OMA.S_mse_2671699

theorem main : ∀ a : ℝ, a ^ 2 < 2 → (2 * (a + 1) / (a + 2)) ^ 2 < 2 := by
  sorry

end OMA.S_mse_2671699
