import Mathlib

/-!
# If C ⊆ B then (A \ B) ∩ C = ∅

The question asks for a proof that for sets `A, B, C`, `C ⊆ B` implies `(A \ B) ∩ C = ∅`.
Formalized here: that statement for sets in any type.

Source: https://math.stackexchange.com/questions/3652088
-/

namespace OMA.S_mse_3652088

theorem main : ∀ (α : Type) (A B C : Set α), C ⊆ B → (A \ B) ∩ C = ∅ := by
  sorry

end OMA.S_mse_3652088
