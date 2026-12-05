import Mathlib

/-!
# Supremum of a union of bounded sets

The question asks for a proof that if `A, B` are bounded subsets of `ℝ`, then `A ∪ B` is bounded and
`sup(A ∪ B) = max(sup A, sup B)`.
Formalized here: for nonempty, bounded-above sets `A, B ⊆ ℝ`, `A ∪ B` is bounded above and `sSup (A ∪ B) = max (sSup A) (sSup B)`.

Source: https://math.stackexchange.com/questions/217514
-/

namespace OMA.S_mse_217514

theorem main : ∀ A B : Set ℝ, A.Nonempty → B.Nonempty → BddAbove A → BddAbove B → BddAbove (A ∪ B) ∧ sSup (A ∪ B) = max (sSup A) (sSup B) := by
  sorry

end OMA.S_mse_217514
