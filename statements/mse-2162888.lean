import Mathlib

/-!
# The sum of a Pythagorean triple is even

The question asks to prove that the sum `a + b + c` of a Pythagorean triple `a^2 + b^2 = c^2` is always even. Formalized for all integers `a, b, c`.

Source: https://math.stackexchange.com/questions/2162888
-/

namespace OMA.S_mse_2162888

theorem main : ∀ a b c : ℤ, a ^ 2 + b ^ 2 = c ^ 2 → Even (a + b + c) := by
  sorry

end OMA.S_mse_2162888
