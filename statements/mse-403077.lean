import Mathlib

/-!
# The product of two reals with fixed sum is maximal when they are equal

The question asks to prove that for two real numbers with a fixed sum `s`, the product is largest when the numbers are equal.
Formalized here: `x + y = s` gives `x y ≤ (s/2)^2`, with equality iff `x = y`.

Source: https://math.stackexchange.com/questions/403077
-/

namespace OMA.S_mse_403077

theorem main : ∀ s x y : ℝ, x + y = s → x * y ≤ (s / 2) ^ 2 ∧ (x * y = (s / 2) ^ 2 ↔ x = y) := by
  sorry

end OMA.S_mse_403077
