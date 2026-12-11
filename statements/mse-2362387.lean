import Mathlib

/-!
# A 3x3 determinant equals a Vandermonde product

The question asks to prove that the determinant of the matrix with rows `(1, a, bc)`, `(1, b, ca)`,
`(1, c, ab)` equals the Vandermonde product `(c - a)(b - a)(c - b)`. Formalized here over `ℝ`.

Source: https://math.stackexchange.com/questions/2362387
-/

namespace OMA.S_mse_2362387

theorem main : ∀ a b c : ℝ, Matrix.det !![(1 : ℝ), a, b * c; 1, b, c * a; 1, c, a * b] = (c - a) * (b - a) * (c - b) := by
  sorry

end OMA.S_mse_2362387
