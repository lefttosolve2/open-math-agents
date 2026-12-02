import Mathlib

/-!
# A = B if and only if A × A = B × B

The question asks for a proof that `A = B ⟺ A × A = B × B`.
Formalized here: for sets `A, B` of a type `α`, `A = B ↔ A ×ˢ A = B ×ˢ B`.

Source: https://math.stackexchange.com/questions/1560043
-/

namespace OMA.S_mse_1560043

theorem main : ∀ (α : Type) (A B : Set α), A = B ↔ A ×ˢ A = B ×ˢ B := by
  sorry

end OMA.S_mse_1560043
