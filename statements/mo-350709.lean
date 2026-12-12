import Mathlib

/-!
# Eigenvectors of a projected diagonal matrix
Source: https://mathoverflow.net/questions/350709
Let A = diag(l_1,...,l_n), w a unit vector, P = I - w w^T, B = P A P. For a unit eigenvector v of B with
nonzero eigenvalue mu not equal to any l_i, the overlaps with the coordinate vectors are explicit:
the secular equation sum w_i^2/(l_i - mu) = 0 holds, and v_i^2 = (w_i/(l_i-mu))^2 / sum_k (w_k/(l_k-mu))^2.
This answers the asker's question about the relation between <e_i, v_j> and the eigenvalues of A and B.
-/

namespace OMA.S_mo_350709

theorem main : ∀ (n : ℕ) (l w v : Fin n → ℝ) (μ : ℝ),
    w ⬝ᵥ w = 1 → v ⬝ᵥ v = 1 → μ ≠ 0 → (∀ i, l i ≠ μ) →
    ((1 - Matrix.vecMulVec w w) * Matrix.diagonal l * (1 - Matrix.vecMulVec w w)).mulVec v = μ • v →
    (∑ i, w i ^ 2 / (l i - μ) = 0 ∧
      ∀ i, v i ^ 2 = (w i / (l i - μ)) ^ 2 / ∑ k, (w k / (l k - μ)) ^ 2) := by
  sorry

end OMA.S_mo_350709
