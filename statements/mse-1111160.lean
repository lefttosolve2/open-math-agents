import Mathlib

/-!
# The rationals under multiplication are not a group

The question asks whether the rational numbers form a group under multiplication.
Formalized here: not every rational number has a multiplicative inverse.

Source: https://math.stackexchange.com/questions/1111160
-/

namespace OMA.S_mse_1111160

theorem main : ¬ ∀ x : ℚ, ∃ y : ℚ, x * y = 1 := by
  sorry

end OMA.S_mse_1111160
