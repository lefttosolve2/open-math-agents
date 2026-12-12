import Mathlib

/-!
# ker A = ker AᵀA for a real matrix A

The question: prove that for a real matrix `A`, `ker A = ker AᵀA`. Stated elementwise for a real `m × n` matrix. If `AᵀAx = 0`, then `(Ax)·(Ax) = x·(AᵀAx) = 0`, so `Ax = 0`; the other inclusion is immediate.

Source: https://math.stackexchange.com/questions/1025469
-/

namespace OMA.S_mse_1025469

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ), A.mulVec x = 0 ↔ (A.transpose * A).mulVec x = 0 := by
  sorry

end OMA.S_mse_1025469
