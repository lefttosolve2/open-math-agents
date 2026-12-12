import Mathlib

/-!
# If A is an invertible real n × n matrix with A³ + A = 0, then det(A⁴) = 1, and n is forced to be even

The question: `A` is an invertible real `n × n` matrix, `n` even, with `A³ + A = 0`; compute `det(A⁴)`, and is the evenness of `n` needed? Stated without assuming `n` even: `det(A⁴) = 1`, and `n` is even anyway. Cancelling the unit `A` in `A(A² + I) = 0` gives `A² = −I`, so `A⁴ = I`; and `det(A)² = det(−I) = (−1)ⁿ` forces `n` even, so that hypothesis is redundant.

Source: https://math.stackexchange.com/questions/3050353
-/

namespace OMA.S_mse_3050353

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A → A ^ 3 + A = 0 → (A ^ 4).det = 1 ∧ Even n := by
  sorry

end OMA.S_mse_3050353
