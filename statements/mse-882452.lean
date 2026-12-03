import Mathlib

/-!
# |A union B| = |A| + |B| for disjoint finite sets

The question asks for an induction proof that, for disjoint finite sets `A, B`, `|A ∪ B| = |A| + |B|`.
Formalized here: that equality for finsets.

Source: https://math.stackexchange.com/questions/882452
-/

namespace OMA.S_mse_882452

theorem main : ∀ (α : Type) [DecidableEq α] (A B : Finset α), Disjoint A B → (A ∪ B).card = A.card + B.card := by
  sorry

end OMA.S_mse_882452
