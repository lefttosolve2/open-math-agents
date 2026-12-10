import Mathlib

namespace OMA.S_mo_119066

/-!
MathOverflow 119066: 2x2 subdeterminants of a matrix
https://mathoverflow.net/questions/119066

If n ≥ 3 and two invertible n × n matrices A and B over a field K have the
same determinants on all corresponding 2 × 2 submatrices, then A = B or A = -B.
-/

theorem main :
    ∀ (K : Type) [Field K] (n : ℕ), 3 ≤ n →
      ∀ (A B : Matrix (Fin n) (Fin n) K),
        IsUnit A.det → IsUnit B.det →
        (∀ i₁ i₂ j₁ j₂ : Fin n,
          A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ =
          B i₁ j₁ * B i₂ j₂ - B i₁ j₂ * B i₂ j₁) →
        A = B ∨ A = -B := by
  sorry

end OMA.S_mo_119066
