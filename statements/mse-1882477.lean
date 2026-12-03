import Mathlib

/-!
# The fallacy (-1)^3 = ((-1)^6)^(1/2) = 1

The question asks what is wrong with `(-1)^3 = (-1)^(6·1/2) = ((-1)^6)^(1/2) = 1`.
Formalized here: with real powers, `(-1)^3` is not equal to `((-1)^6)^(1/2)`.

Source: https://math.stackexchange.com/questions/1882477
-/

namespace OMA.S_mse_1882477

theorem main : (-1 : ℝ) ^ 3 ≠ (((-1 : ℝ) ^ 6) ^ (1 / 2 : ℝ)) := by
  sorry

end OMA.S_mse_1882477
