import Mathlib

/-!
# For a 4 × 4 real symmetric A, tr(A² + A + I) ≥ 3

The question: `A` is a `4 × 4` real symmetric matrix; show that the trace of `A² + A + I` cannot be less than `3`. With `A` symmetric, `tr(A²) = Σᵢⱼ aᵢⱼ²`, so `tr(A² + A + I) = 2Σ_{i<j} aᵢⱼ² + Σᵢ (aᵢᵢ + 1/2)² + 3 ≥ 3`.

Source: https://math.stackexchange.com/questions/4684977
-/

namespace OMA.S_mse_4684977

theorem main : ∀ A : Matrix (Fin 4) (Fin 4) ℝ, A.transpose = A → 3 ≤ (A ^ 2 + A + 1).trace := by
  sorry

end OMA.S_mse_4684977
