import Mathlib

/-!
# X × (Y ∪ Z) = (X × Y) ∪ (X × Z)

The question asks whether `X × (Y ∪ Z) = (X × Y) ∪ (X × Z)` for all sets.
Formalized here: the identity for sets in any types.

Source: https://math.stackexchange.com/questions/550782
-/

namespace OMA.S_mse_550782

theorem main : ∀ (α β : Type) (X : Set α) (Y Z : Set β), X ×ˢ (Y ∪ Z) = X ×ˢ Y ∪ X ×ˢ Z := by
  sorry

end OMA.S_mse_550782
