import Mathlib

/-!
# If A² = A, then (I − 2A)⁻¹ = I − 2A

The question: for a square matrix with `A² = A`, prove `I − 2A = (I − 2A)⁻¹`, and whether distributivity may be used. Stated for real `n × n` matrices, with `⁻¹` the matrix inverse. `(I − 2A)(I − 2A) = I − 4A + 4A² = I`, so `I − 2A` is its own inverse.

Source: https://math.stackexchange.com/questions/2927102
-/

namespace OMA.S_mse_2927102

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A * A = A → (1 - (2 : ℝ) • A)⁻¹ = 1 - (2 : ℝ) • A := by
  sorry

end OMA.S_mse_2927102
