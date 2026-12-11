import Mathlib

/-!
# An odd-dimensional antisymmetric real matrix has determinant zero

The question asks to show that a `(2n+1) × (2n+1)` antisymmetric matrix `A` (`A = -Aᵀ`) has `det A = 0`.
Formalized here for real matrices.

Source: https://math.stackexchange.com/questions/1287709
-/

namespace OMA.S_mse_1287709

theorem main : ∀ (n : ℕ) (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ), A = -A.transpose → A.det = 0 := by
  sorry

end OMA.S_mse_1287709
