import Mathlib

/-!
# x^35 + 5x^19 + 11x^3 is divisible by 17 for every integer x

The question asks for all `x` such that `x³⁵ + 5x¹⁹ + 11x³` is divisible by `17`.
The answer is every integer; formalized here as: for every integer `x`, `17 ∣ x³⁵ + 5x¹⁹ + 11x³`.

Source: https://math.stackexchange.com/questions/2371704
-/

namespace OMA.S_mse_2371704

theorem main : ∀ x : ℤ, 17 ∣ x ^ 35 + 5 * x ^ 19 + 11 * x ^ 3 := by
  sorry

end OMA.S_mse_2371704
