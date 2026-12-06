import Mathlib

/-!
# A real eigenvalue of a symmetric orthogonal matrix is 1 or −1

The question: prove that if `A` is a symmetric orthogonal matrix, then `1` and `−1` are the only eigenvalues. Stated for a real `n × n` matrix with `Aᵀ = A`, `AᵀA = I`, and a real eigenvalue `c` with eigenvector `v ≠ 0`, concluding `c = 1` or `c = −1`. `A² = I`, so `v = A²v = c²v`, hence `c² = 1`.

Source: https://math.stackexchange.com/questions/1562861
-/

namespace OMA.S_mse_1562861

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (v : Fin n → ℝ), A.transpose = A → A.transpose * A = 1 → v ≠ 0 → Matrix.mulVec A v = c • v → c = 1 ∨ c = -1 := by
  sorry

end OMA.S_mse_1562861
