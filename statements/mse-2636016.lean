import Mathlib

/-!
# The domain of √(x¹² - x⁹ + x⁴ - x + 1) is all of ℝ

The question asks for the domain of `√(x¹² - x⁹ + x⁴ - x + 1)`.
Formalized here over `ℝ`: the set where the radicand is nonnegative is all of `ℝ`.

Source: https://math.stackexchange.com/questions/2636016
-/

namespace OMA.S_mse_2636016

theorem main : {x : ℝ | 0 ≤ x ^ 12 - x ^ 9 + x ^ 4 - x + 1} = Set.univ := by
  sorry

end OMA.S_mse_2636016
