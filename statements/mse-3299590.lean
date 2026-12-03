import Mathlib

/-!
# (A - B) ∪ (B - C) = (A ∪ B) - (B ∩ C)

The question asks for a proof of `(A - B) ∪ (B - C) = (A ∪ B) - (B ∩ C)`.
Formalized here: that identity for sets in any type.

Source: https://math.stackexchange.com/questions/3299590
-/

namespace OMA.S_mse_3299590

theorem main : ∀ (α : Type) (A B C : Set α), (A \ B) ∪ (B \ C) = (A ∪ B) \ (B ∩ C) := by
  sorry

end OMA.S_mse_3299590
