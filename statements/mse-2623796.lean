import Mathlib

/-!
# A \ (A \ B) = A ∩ B

The question asks for a proof that `A ∖ (A ∖ B) = A ∩ B`.
Formalized here: for sets `A, B` of a type `α`, that identity.

Source: https://math.stackexchange.com/questions/2623796
-/

namespace OMA.S_mse_2623796

theorem main : ∀ (α : Type) (A B : Set α), A \ (A \ B) = A ∩ B := by
  sorry

end OMA.S_mse_2623796
