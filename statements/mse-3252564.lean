import Mathlib

/-!
# For A = [[0, 1], [1, 1]], tr(Aᵏ) = tr(Aᵏ⁻¹) + tr(Aᵏ⁻²)

The question: if `A = [[0, 1], [1, 1]]`, then `tr(Aᵏ) = tr(Aᵏ⁻¹) + tr(Aᵏ⁻²)`. Real entries, `k ≥ 2`. `A² = A + I`, so `Aᵏ = Aᵏ⁻² A² = Aᵏ⁻¹ + Aᵏ⁻²`, and the trace is additive.

Source: https://math.stackexchange.com/questions/3252564
-/

namespace OMA.S_mse_3252564

theorem main : ∀ k : ℕ, 2 ≤ k → Matrix.trace ((!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ k) = Matrix.trace ((!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ (k - 1)) + Matrix.trace ((!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ (k - 2)) := by
  sorry

end OMA.S_mse_3252564
