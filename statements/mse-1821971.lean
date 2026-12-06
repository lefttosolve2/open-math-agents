import Mathlib

/-!
# det [[1, 1, 1], [a, b, c], [a³, b³, c³]] = (a − b)(b − c)(c − a)(a + b + c)

The question: prove that the determinant with rows `(1, 1, 1)`, `(a, b, c)`, `(a³, b³, c³)` equals `(a − b)(b − c)(c − a)(a + b + c)`. Stated over `ℝ`. Expand along the first row and factor.

Source: https://math.stackexchange.com/questions/1821971
-/

namespace OMA.S_mse_1821971

theorem main : ∀ a b c : ℝ, Matrix.det (!![1, 1, 1; a, b, c; a ^ 3, b ^ 3, c ^ 3]) = (a - b) * (b - c) * (c - a) * (a + b + c) := by
  sorry

end OMA.S_mse_1821971
