import Mathlib

/-!
# If sin A + sin B + sin C = cos A + cos B + cos C = 0, then cos 3A + cos 3B + cos 3C = 3 cos(A+B+C)

The question: if `sin A + sin B + sin C = cos A + cos B + cos C = 0`, prove `cos 3A + cos 3B + cos 3C = 3 cos(A + B + C)`. With `cos 3x = cos³x − 3 cos x sin²x` and `cos(A+B+C)` expanded, substituting `cos C = −cos A − cos B` and `sin C = −sin A − sin B` turns the claim into a polynomial identity (the real part of `u³ + v³ + w³ = 3uvw` when `u + v + w = 0`).

Source: https://math.stackexchange.com/questions/1970511
-/

namespace OMA.S_mse_1970511

theorem main : ∀ A B C : ℝ, Real.sin A + Real.sin B + Real.sin C = 0 → Real.cos A + Real.cos B + Real.cos C = 0 → Real.cos (3 * A) + Real.cos (3 * B) + Real.cos (3 * C) = 3 * Real.cos (A + B + C) := by
  sorry

end OMA.S_mse_1970511
