import Mathlib

/-!
# AᵀA need not be invertible

The question asks whether there is any guarantee that `A'A` has an inverse for a matrix `A`.
Formalized here: it is not true that for every real matrix `A` (of any size) the determinant of `Aᵀ * A` is a unit;
the zero matrix is a counterexample.

Source: https://math.stackexchange.com/questions/2371218
-/

namespace OMA.S_mse_2371218

theorem main : ¬ ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), IsUnit (Matrix.transpose A * A).det := by
  sorry

end OMA.S_mse_2371218
