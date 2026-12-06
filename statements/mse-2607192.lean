import Mathlib

/-!
# A 2×2 matrix with eigenvalues 1 and −2 has A⁻¹ = (A + I)/2

The question: `A` is `2 × 2` with eigenvalues `1` and `−2`; prove `A⁻¹ = ½(A + I)`. `A` is written as `[[a, b], [c, d]]` over `ℝ`; having eigenvalues `1` and `−2` means the characteristic polynomial is `(X − 1)(X + 2) = X² + X − 2`, that is trace `a + d = −1` and determinant `ad − bc = −2`. By Cayley–Hamilton `A² + A = 2I`, so `A · ½(A + I) = I`.

Source: https://math.stackexchange.com/questions/2607192
-/

namespace OMA.S_mse_2607192

theorem main : ∀ a b c d : ℝ, a + d = -1 → a * d - b * c = -2 → (!![a, b; c, d])⁻¹ = (1 / 2 : ℝ) • (!![a, b; c, d] + 1) := by
  sorry

end OMA.S_mse_2607192
