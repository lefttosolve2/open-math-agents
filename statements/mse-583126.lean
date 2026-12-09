import Mathlib

/-!
# x³ + y⁴ = 7 has no integer solutions

The question: prove that `x³ + y⁴ = 7` has no integer solutions. Modulo `13`, cubes lie in `{0, 1, 5, 8, 12}` and fourth powers in `{0, 1, 3, 9}`, and no sum of one of each is `7`.

Source: https://math.stackexchange.com/questions/583126
-/

namespace OMA.S_mse_583126

theorem main : ∀ x y : ℤ, x ^ 3 + y ^ 4 ≠ 7 := by
  sorry

end OMA.S_mse_583126
