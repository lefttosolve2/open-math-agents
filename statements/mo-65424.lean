import Mathlib

namespace OMA.S_mo_65424

/-!
MathOverflow 65424: Determinant of sum of positive definite matrices
https://mathoverflow.net/questions/65424

For any `n ≥ 1` and any symmetric positive definite `n × n` real matrices `A` and `B`,
`det(A + B) ≥ det(A) + det(B)`.
-/

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (A B : Matrix (Fin n) (Fin n) ℝ),
        A.PosDef → B.PosDef →
        A.det + B.det ≤ (A + B).det := by
  sorry

end OMA.S_mo_65424
