import Mathlib

/-!
# |x| + |y| + |z| ≤ |x+y-z| + |x-y+z| + |-x+y+z|

The question: for all real `x, y, z`, prove `|x| + |y| + |z| ≤ |x + y - z| + |x - y + z| + |-x + y + z|`.

Source: https://math.stackexchange.com/questions/2112583
-/

namespace OMA.S_mse_2112583

theorem main : ∀ x y z : ℝ, |x| + |y| + |z| ≤ |x + y - z| + |x - y + z| + |-x + y + z| := by
  sorry

end OMA.S_mse_2112583
