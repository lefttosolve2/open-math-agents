import Mathlib

/-!
# If αᵀα = 1, then A = I − ααᵀ satisfies A² = A

The question: `A = Iₙ − ααᵀ`, where `α` is an `n × 1` column vector with `αᵀα = 1`; show `A² = A`. Real entries; `αᵀα = 1` is the `1 × 1` identity. `(ααᵀ)(ααᵀ) = α(αᵀα)αᵀ = ααᵀ`, so `(I − ααᵀ)² = I − 2ααᵀ + ααᵀ = I − ααᵀ`.

Source: https://math.stackexchange.com/questions/3210798
-/

namespace OMA.S_mse_3210798

theorem main : ∀ (n : ℕ) (α : Matrix (Fin n) (Fin 1) ℝ), α.transpose * α = 1 → (1 - α * α.transpose) ^ 2 = 1 - α * α.transpose := by
  sorry

end OMA.S_mse_3210798
