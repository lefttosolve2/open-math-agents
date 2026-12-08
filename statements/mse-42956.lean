import Mathlib

/-!
# x³ + y³ + z³ = 2011 has no integer solutions

The question (olympiad): solve `x³ + y³ + z³ = 2011` in integers. There are no solutions: cubes are `0, 1` or `8 (mod 9)`, so a sum of three cubes is never `4 (mod 9)`, while `2011 ≡ 4 (mod 9)`.

Source: https://math.stackexchange.com/questions/42956
-/

namespace OMA.S_mse_42956

theorem main : ∀ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 ≠ 2011 := by
  sorry

end OMA.S_mse_42956
