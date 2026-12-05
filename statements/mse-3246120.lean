import Mathlib

/-!
# (A x C) \ (B x C) = (A \ B) x C

The question asks for a proof of the set identity `(A × C) \ (B × C) = (A \ B) × C`.

Source: https://math.stackexchange.com/questions/3246120
-/

namespace OMA.S_mse_3246120

theorem main : ∀ (α β : Type) (A B : Set α) (C : Set β), (A ×ˢ C) \ (B ×ˢ C) = (A \ B) ×ˢ C := by
  sorry

end OMA.S_mse_3246120
