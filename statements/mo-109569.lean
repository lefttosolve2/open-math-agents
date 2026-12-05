import Mathlib

open scoped Matrix

namespace OMA.S_mo_109569

/-- The function in the question is a quotient of two polynomials
computable once from the matrix and vector. Away from singular parameter
values it can then be evaluated without inverting a matrix at each point. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
    ∃ N D : Polynomial ℝ, D.natDegree ≤ n ∧
      ∀ k : ℝ, let Aₖ := A + k • 1
        Aₖ.det ≠ 0 → D.eval k = Aₖ.det ∧
          x ⬝ᵥ ((Aₖ⁻¹ * A) *ᵥ x) = N.eval k / D.eval k := by
  sorry

end OMA.S_mo_109569
