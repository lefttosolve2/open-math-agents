import Mathlib

/-!
# (a^2+2)(b^2+2)(c^2+2) >= 9(ab+bc+ca)

The question asks: for nonnegative reals `a, b, c`, prove `(a^2+2)(b^2+2)(c^2+2) ≥ 9(ab+bc+ca)`.

Source: https://math.stackexchange.com/questions/834025
-/

namespace OMA.S_mse_834025

theorem main : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 9 * (a * b + b * c + c * a) ≤ (a ^ 2 + 2) * (b ^ 2 + 2) * (c ^ 2 + 2) := by
  sorry

end OMA.S_mse_834025
