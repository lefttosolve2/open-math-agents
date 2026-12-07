import Mathlib

/-!
# arctan(2/3) = ½ arctan(12/5)

The question: show `arctan(2/3) = ½ arctan(12/5)`. Since `(2/3)(2/3) < 1`, the addition formula gives `2 arctan(2/3) = arctan((4/3)/(5/9)) = arctan(12/5)`.

Source: https://math.stackexchange.com/questions/523625
-/

namespace OMA.S_mse_523625

theorem main : Real.arctan (2 / 3) = 1 / 2 * Real.arctan (12 / 5) := by
  sorry

end OMA.S_mse_523625
