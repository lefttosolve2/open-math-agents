import Mathlib

/-!
# Idempotent matrices are diagonalizable

The question asks whether a square matrix A with A^2 = A is diagonalizable.
Formalized here: for every field K and every n×n matrix A over K with A * A = A, the eigenspaces of A (as a linear map on K^n) together span K^n, which is diagonalizability over a finite-dimensional space.

Source: https://math.stackexchange.com/questions/2565773
-/

namespace OMA.S_mse_2565773

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K), A * A = A →
    ⨆ μ : K, Module.End.eigenspace (Matrix.toLin' A) μ = ⊤ := by
  sorry

end OMA.S_mse_2565773
