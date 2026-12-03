import Mathlib

/-!
# Quadrilaterals from 25 points of which 7 are collinear

There are `25` points in the plane, `7` of them collinear. The number of quadrilaterals is
`C(25,4) - C(7,4) - C(7,3)·C(18,1) = 11985`.

Source: https://math.stackexchange.com/questions/1421476
-/

namespace OMA.S_mse_1421476

theorem main : Nat.choose 25 4 - Nat.choose 7 4 - Nat.choose 7 3 * Nat.choose 18 1 = 11985 := by
  sorry

end OMA.S_mse_1421476
