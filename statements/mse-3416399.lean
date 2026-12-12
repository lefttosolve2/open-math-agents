import Mathlib

/-!
# A x (B minus C) = (A x B) minus (A x C)

The question asks how to prove `A × (B \ C) = (A × B) \ (A × C)`.
Formalized here: the identity for sets `A : Set α` and `B C : Set β`.

Source: https://math.stackexchange.com/questions/3416399
-/

namespace OMA.S_mse_3416399

theorem main : ∀ (α β : Type) (A : Set α) (B C : Set β), A ×ˢ (B \ C) = (A ×ˢ B) \ (A ×ˢ C) := by
  sorry

end OMA.S_mse_3416399
