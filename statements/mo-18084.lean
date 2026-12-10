import Mathlib

namespace OMA.S_mo_18084

/-!
MathOverflow 18084: Is the Jaccard distance a distance?
https://mathoverflow.net/questions/18084

For any three nonempty finite sets `A`, `B`, `C`, the Jaccard distance
`J(X, Y) = 1 - |X ∩ Y| / |X ∪ Y|` satisfies the triangle inequality:
`J(A, C) ≤ J(A, B) + J(B, C)`.
-/

theorem main :
    ∀ {α : Type*} [DecidableEq α] (A B C : Finset α),
      A.Nonempty → B.Nonempty → C.Nonempty →
      (1 - ((A ∩ C).card : ℝ) / ((A ∪ C).card : ℝ)) ≤
        (1 - ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ)) +
        (1 - ((B ∩ C).card : ℝ) / ((B ∪ C).card : ℝ)) := by
  sorry

end OMA.S_mo_18084
