import Mathlib

/-!
# A finite subset with the same cardinality as its superset is equal to it

The question asks for a proof that if `A` and `B` are finite sets with `A ⊆ B` and `|A| = |B|` then `A = B`.
Formalized here: that statement for finsets.

Source: https://math.stackexchange.com/questions/2953212
-/

namespace OMA.S_mse_2953212

theorem main : ∀ (α : Type) (A B : Finset α), A ⊆ B → A.card = B.card → A = B := by
  sorry

end OMA.S_mse_2953212
