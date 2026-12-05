import Mathlib

/-!
# A minus (A minus B) equals A intersect B

The question asks for a proof that `A ∖ (A ∖ B) = A ∩ B`.
Formalized here: for sets `A B`, `A \ (A \ B) = A ∩ B`.

Source: https://math.stackexchange.com/questions/1256981
-/

namespace OMA.S_mse_1256981

theorem main : ∀ (α : Type) (A B : Set α), A \ (A \ B) = A ∩ B := by
  sorry

end OMA.S_mse_1256981
