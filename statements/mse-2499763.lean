import Mathlib

/-!
# A real 2×2 matrix with trace 0 and negative determinant has a real eigenvector

The question: `T : ℝ² → ℝ²` is linear with `tr T = 0` and `det T < 0`; prove `Tv = αv` for some `α ∈ ℝ` (and some nonzero `v`). `T` is written as the matrix `[[a, b], [c, d]]`. With `d = −a`, `a² + bc = −det T > 0`; put `s = √(a² + bc)`. If `b ≠ 0`, `v = (b, s − a)` has `Tv = sv`; if `b = 0`, `v = (0, 1)` has `Tv = −av`.

Source: https://math.stackexchange.com/questions/2499763
-/

namespace OMA.S_mse_2499763

theorem main : ∀ a b c d : ℝ, a + d = 0 → a * d - b * c < 0 → ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ ∃ α : ℝ, Matrix.mulVec !![a, b; c, d] v = α • v := by
  sorry

end OMA.S_mse_2499763
