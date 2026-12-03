import Mathlib

/-!
# x + y = (x - y)^2 has infinitely many integer solutions

The equation `x + y = (x - y)²` has infinitely many integer solutions.

Source: https://math.stackexchange.com/questions/4662623
-/

namespace OMA.S_mse_4662623

theorem main : Set.Infinite {p : ℤ × ℤ | p.1 + p.2 = (p.1 - p.2) ^ 2} := by
  sorry

end OMA.S_mse_4662623
