import Mathlib

/-!
# If A² − 4A = 4I, then A + I is invertible

The question: `A` is an `N × N` matrix with `A² − 4A = 4I`; show that `A + I` is invertible. Stated over any field, with `4A` and `4I` written as scalar multiples. `(A + I)(5I − A) = 5A − A² + 5I − A = I`, so `det(A + I)·det(5I − A) = 1`.

Source: https://math.stackexchange.com/questions/29362
-/

namespace OMA.S_mse_29362

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K), A ^ 2 - (4 : K) • A = (4 : K) • (1 : Matrix (Fin n) (Fin n) K) → IsUnit (A + 1) := by
  sorry

end OMA.S_mse_29362
