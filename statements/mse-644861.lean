import Mathlib

/-!
# Numbers of the form a² + b² + 4ab are closed under multiplication

The question: if both integers `x` and `y` can be represented as `a² + b² + 4ab`, prove that `xy` can also be represented in this form. Since `a² + b² + 4ab = (a + 2b)² − 3b²`, write `x = u² − 3v²`, `y = U² − 3V²`; then `xy = (uU + 3vV)² − 3(uV + vU)²`, which is `e² + f² + 4ef` with `f = uV + vU` and `e = uU + 3vV − 2f`.

Source: https://math.stackexchange.com/questions/644861
-/

namespace OMA.S_mse_644861

theorem main : ∀ x y : ℤ, (∃ a b : ℤ, x = a ^ 2 + b ^ 2 + 4 * a * b) → (∃ c d : ℤ, y = c ^ 2 + d ^ 2 + 4 * c * d) → ∃ e f : ℤ, x * y = e ^ 2 + f ^ 2 + 4 * e * f := by
  sorry

end OMA.S_mse_644861
