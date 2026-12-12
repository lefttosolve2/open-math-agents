import Mathlib

/-!
# No real 3 × 3 matrix A satisfies A⁻¹ = I − 2A

The question: `A` is a real `3 × 3` matrix with `A⁻¹ = I − 2A`; find `det A`. No such matrix exists, so the question has no answer. Stated: there is no real `3 × 3` matrix with `A(I − 2A) = I` (for square matrices this one-sided identity is the same as `A⁻¹ = I − 2A`). From `A − 2A² = I`, `(4A − I)² = 16A² − 8A + I = −7I`, so `det(4A − I)² = det(−7I) = −343 < 0`, which is impossible.

Source: https://math.stackexchange.com/questions/260512
-/

namespace OMA.S_mse_260512

theorem main : ¬ ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A * (1 - (2 : ℝ) • A) = 1 := by
  sorry

end OMA.S_mse_260512
