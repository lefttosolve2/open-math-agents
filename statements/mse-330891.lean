import Mathlib

/-!
# (Aᵀx)·y = x·(Ay)

The question asks why `(A^T x) · y = x · (A y)` holds.
Formalized here: for a real `m × n` matrix `A` and vectors `x` (length `m`) and `y` (length `n`),
`dotProduct (Aᵀ.mulVec x) y = dotProduct x (A.mulVec y)`.

Source: https://math.stackexchange.com/questions/330891
-/

namespace OMA.S_mse_330891

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ), dotProduct ((Matrix.transpose A).mulVec x) y = dotProduct x (A.mulVec y) := by
  sorry

end OMA.S_mse_330891
