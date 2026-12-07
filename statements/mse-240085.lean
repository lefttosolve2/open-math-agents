import Mathlib

/-!
# If A + A² = I, then A is invertible

The question: `A` is an `n × n` matrix with `A + A² = I`; prove that `A` is invertible. Stated over any field. `A(A + I) = A² + A = I`, so `det A · det(A + I) = 1`.

Source: https://math.stackexchange.com/questions/240085
-/

namespace OMA.S_mse_240085

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K), A + A ^ 2 = 1 → IsUnit A := by
  sorry

end OMA.S_mse_240085
