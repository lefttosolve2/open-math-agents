import Mathlib

/-! Source: https://mathoverflow.net/questions/353230 -/

namespace OMA.S_mo_353230

open Matrix

/-- Extend a real matrix to complex scalars for its spectrum. -/
def complexify {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  A.map Complex.ofReal

/-- For a real symmetric matrix perturbed by a real skew-symmetric matrix, the distance between their spectral abscissas is at most the original spectral abscissa minus the average of the original eigenvalues. In particular the estimate holds for the block-diagonal skew perturbations in the question. -/
theorem main : ∀ (n : ℕ), 0 < n →
  ∀ (A S : Matrix (Fin n) (Fin n) ℝ), Aᵀ = A → Sᵀ = -S →
  ∀ α : ℝ, (α : ℂ) ∈ (complexify A).charpoly.roots →
    (∀ z ∈ (complexify A).charpoly.roots, z.re ≤ α) →
    ∃ μ ∈ (complexify (A + S)).charpoly.roots,
      (∀ z ∈ (complexify (A + S)).charpoly.roots, z.re ≤ μ.re) ∧
      |α - μ.re| ≤ α - A.trace / n := by sorry

end OMA.S_mo_353230
