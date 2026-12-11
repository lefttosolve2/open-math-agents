import Mathlib

/-!
# {a + sqrt2 b} with rational a, b is closed under multiplication

The question asks for a proof that `{a + √2 b | a, b ∈ ℚ}` is closed under multiplication.
Formalized here: the product of two such numbers is again `e + √2 f` with `e, f` rational.

Source: https://math.stackexchange.com/questions/3741238
-/

namespace OMA.S_mse_3741238

theorem main : ∀ a b c d : ℚ, ∃ e f : ℚ, ((a : ℝ) + Real.sqrt 2 * b) * ((c : ℝ) + Real.sqrt 2 * d) = e + Real.sqrt 2 * f := by
  sorry

end OMA.S_mse_3741238
