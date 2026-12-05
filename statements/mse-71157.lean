import Mathlib

/-!
# Dividing fractions

The question asks for a proof of `(a/b)/(c/d) = ad/(bc)`.
Formalized here: for reals `a, b, c, d` with `b, c, d ≠ 0`, that identity.

Source: https://math.stackexchange.com/questions/71157
-/

namespace OMA.S_mse_71157

theorem main : ∀ a b c d : ℝ, b ≠ 0 → c ≠ 0 → d ≠ 0 → (a / b) / (c / d) = a * d / (b * c) := by
  sorry

end OMA.S_mse_71157
