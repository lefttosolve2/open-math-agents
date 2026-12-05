import Mathlib

/-!
# A matrix identity with a cube root of unity ω

The question: if `ω` is a complex cube root of unity, show that `([[1, ω, ω²], [ω, ω², 1], [ω², 1, ω]] + [[ω, ω², 1], [ω², 1, ω], [ω, ω², 1]]) · (1, ω, ω²)ᵀ` is the zero vector. "Cube root of unity" is read as a non-real one (`ω³ = 1`, `ω ≠ 1`); for `ω = 1` the claim is false.

Source: https://math.stackexchange.com/questions/396248
-/

namespace OMA.S_mse_396248

theorem main : ∀ ω : ℂ, ω ^ 3 = 1 → ω ≠ 1 → Matrix.mulVec ((!![1, ω, ω ^ 2; ω, ω ^ 2, 1; ω ^ 2, 1, ω] + !![ω, ω ^ 2, 1; ω ^ 2, 1, ω; ω, ω ^ 2, 1]) : Matrix (Fin 3) (Fin 3) ℂ) ![1, ω, ω ^ 2] = 0 := by
  sorry

end OMA.S_mse_396248
