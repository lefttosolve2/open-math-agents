import Mathlib

/-!
# a^a b^b > ((a+b)/2)^(a+b) for a not equal to b

The question asks to prove `a^a b^b > ((a+b)/2)^(a+b)` where `a != b`.
Formalized here for positive reals `a` and `b`.

Source: https://math.stackexchange.com/questions/689667
-/

namespace OMA.S_mse_689667

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → a ≠ b → ((a + b) / 2) ^ (a + b) < a ^ a * b ^ b := by
  sorry

end OMA.S_mse_689667
