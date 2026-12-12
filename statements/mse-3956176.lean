import Mathlib

/-!
# A ⊆ C and B ⊆ D imply A × B = (A × D) ∩ (C × B)

The question asks for a proof that if `A ⊆ C` and `B ⊆ D` then `A × B = (A × D) ∩ (C × B)`.
Formalized here: for sets `A C : Set α` and `B D : Set β`, `A ⊆ C → B ⊆ D → A ×ˢ B = (A ×ˢ D) ∩ (C ×ˢ B)`.

Source: https://math.stackexchange.com/questions/3956176
-/

namespace OMA.S_mse_3956176

theorem main : ∀ (α β : Type) (A C : Set α) (B D : Set β), A ⊆ C → B ⊆ D → A ×ˢ B = (A ×ˢ D) ∩ (C ×ˢ B) := by
  sorry

end OMA.S_mse_3956176
