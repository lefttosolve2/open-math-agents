import Mathlib

/-!
# (A + 2I)² = 0 implies A + I is invertible

The question: for a square matrix `A` over a field `K` with `(A + 2I)² = 0`, prove that `A + I` is invertible. Expanding, `(A + I)(−A − 3I) = I − (A + 2I)² = I`, so `A + I` has a right inverse and its determinant is a unit.

Source: https://math.stackexchange.com/questions/2613531
-/

namespace OMA.S_mse_2613531

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K), (A + 2) ^ 2 = 0 → IsUnit (A + 1) := by
  sorry

end OMA.S_mse_2613531
