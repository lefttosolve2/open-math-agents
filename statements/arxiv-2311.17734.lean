import Mathlib

namespace OMA.S_arxiv_2311_17734

open Matrix

/-- Proposition 3.2 of Saba Lepsveridze, Aleksandre Saatashvili, and Yufei Zhao,
*Uniacute Spherical Codes*, arXiv:2311.17734. Every positive integer is the
weight of a square weighing matrix with entries in {0, 1, -1}. -/
theorem main :
    ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧
      ∃ Q : Matrix (Fin n) (Fin n) ℤ,
        (∀ i j, Q i j = 0 ∨ Q i j = 1 ∨ Q i j = -1) ∧
          Qᵀ * Q = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  sorry

end OMA.S_arxiv_2311_17734
