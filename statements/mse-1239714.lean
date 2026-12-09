import Mathlib

/-!
# A nonnegative normal matrix is symmetric in size 2 but not in size 3

The question: `A` has non-negative real entries and `AᵀA = AAᵀ`; show `A = Aᵀ` (and, in an edit, the `2 × 2` case). For `2 × 2` it holds: the `(0, 0)` entries give `A₀₁² = A₁₀²`, so `A₀₁ = A₁₀` by non-negativity. For `3 × 3` it fails: the cyclic permutation matrix `[[0, 1, 0], [0, 0, 1], [1, 0, 0]]` is non-negative with `AAᵀ = AᵀA = I` but is not symmetric.

Source: https://math.stackexchange.com/questions/1239714
-/

namespace OMA.S_mse_1239714

theorem main : (∀ A : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 ≤ A i j) → A * A.transpose = A.transpose * A → A = A.transpose) ∧ ¬ (∀ A : Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, 0 ≤ A i j) → A * A.transpose = A.transpose * A → A = A.transpose) := by
  sorry

end OMA.S_mse_1239714
