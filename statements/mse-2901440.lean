import Mathlib

/-!
# If a/(b+c^2) = (a+c^2)/b for nonzero integers a, b, c then a+b+c <= 0

The question asks: if `a, b, c` are nonzero integers with `a/(b+c^2) = (a+c^2)/b`, prove `a + b + c ≤ 0`.
Formalized here with the fractions taken in the rationals.

Source: https://math.stackexchange.com/questions/2901440
-/

namespace OMA.S_mse_2901440

theorem main : ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → (a : ℚ) / (b + c ^ 2) = (a + c ^ 2) / b → a + b + c ≤ 0 := by
  sorry

end OMA.S_mse_2901440
