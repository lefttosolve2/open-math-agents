import Mathlib

namespace OMA.S_mo_118626

/-!
MathOverflow 118626: Real symmetric matrix has real eigenvalues
https://mathoverflow.net/questions/118626

Every `n × n` real symmetric matrix (`n ≥ 1`) has at least one real eigenvalue
with a nonzero real eigenvector.
-/

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ),
        A.transpose = A →
        ∃ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 ∧ A.mulVec v = μ • v := by
  sorry

end OMA.S_mo_118626
