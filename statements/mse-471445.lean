import Mathlib

/-!
# A real n × n matrix with A² = −I has n even and no real eigenvalues

The question: given a real `n × n` matrix `A` with `A^2 = −I`, prove (a) that `n` is even and (b) that `A` has no real eigenvalues. (a) `det(A)² = det(−I) = (−1)ⁿ`, which is negative for odd `n`. (b) If `Av = λv` with `v ≠ 0`, then `−v = A²v = λ²v`, so `(λ² + 1)v = 0`, impossible.

Source: https://math.stackexchange.com/questions/471445
-/

namespace OMA.S_mse_471445

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A ^ 2 = -1 → Even n ∧ ∀ (l : ℝ) (v : Fin n → ℝ), v ≠ 0 → Matrix.mulVec A v ≠ l • v := by
  sorry

end OMA.S_mse_471445
