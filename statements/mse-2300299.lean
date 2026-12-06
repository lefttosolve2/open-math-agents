import Mathlib

/-!
# AB − BA = A for complex n×n matrices implies A is not invertible

The question: suppose `A, B ∈ Mₙ(ℂ)` with `AB − BA = A`; prove `A` is not invertible. Added hypothesis: `n ≥ 1`, since the `0 × 0` matrix is invertible and satisfies the equation. If `A` were invertible, `B − A⁻¹BA = I`, and taking traces gives `0 = n`.

Source: https://math.stackexchange.com/questions/2300299
-/

namespace OMA.S_mse_2300299

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ A B : Matrix (Fin n) (Fin n) ℂ, A * B - B * A = A → ¬ IsUnit A := by
  sorry

end OMA.S_mse_2300299
