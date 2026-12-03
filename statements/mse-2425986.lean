import Mathlib

/-!
# x^3 + 117 y^3 = 5 has no integer solution

The equation `x^3 + 117 y^3 = 5` has no solution in integers. Cubes mod `9` rule it out.

Source: https://math.stackexchange.com/questions/2425986
-/

namespace OMA.S_mse_2425986

theorem main : ∀ x y : ℤ, x ^ 3 + 117 * y ^ 3 ≠ 5 := by
  sorry

end OMA.S_mse_2425986
