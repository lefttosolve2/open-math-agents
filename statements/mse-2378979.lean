import Mathlib

/-!
# x^3 - 24x + k = 0 has at most one integer solution

The question asks to prove that for every integer `k` the equation `x^3 - 24x + k = 0` has at most one integer solution: any two integer solutions are equal.

Source: https://math.stackexchange.com/questions/2378979
-/

namespace OMA.S_mse_2378979

theorem main : ∀ k a b : ℤ, a ^ 3 - 24 * a + k = 0 → b ^ 3 - 24 * b + k = 0 → a = b := by
  sorry

end OMA.S_mse_2378979
